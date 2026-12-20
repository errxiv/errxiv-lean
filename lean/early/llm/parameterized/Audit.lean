import PaperCollection
import Lean
open Lean Elab Command

private def binderShape : Expr → List (Name × BinderInfo)
  | .forallE name _ body binder => (name.eraseMacroScopes, binder) :: binderShape body
  | .mdata _ e => binderShape e
  | _ => []

private def auditModule (path : System.FilePath) (names : List Name) : CommandElabM Unit := do
  let (old, _) ← readModuleData path
  let env ← getEnv
  for name in names do
    let some prior := old.constants.find? (fun i => i.name == name) | throwError "missing baseline {name}"
    let current ← getConstInfo name
    let us := prior.levelParams.map Level.param
    unless current.levelParams.length == us.length do throwError "universe count {name}"
    unless binderShape prior.type == binderShape current.type do throwError "parameter names or binder modes changed {name}: {repr (binderShape prior.type)} vs {repr (binderShape current.type)}"
    let identical := Kernel.isDefEqGuarded env {}
    unless identical (prior.instantiateTypeLevelParams us) (current.instantiateTypeLevelParams us) do
      throwError "type mismatch {name}"
    match prior,current with
    | .defnInfo _, .defnInfo _ =>
      unless identical (prior.instantiateValueLevelParams! us) (current.instantiateValueLevelParams! us) do
        throwError "definition changed {name}"
    | .thmInfo _, .thmInfo _ | .inductInfo _, .inductInfo _ | .ctorInfo _, .ctorInfo _ => pure ()
    | _, _ => throwError "kind changed {name}"
    let axioms ← collectAxioms name
    unless axioms.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do throwError "axioms {name}: {axioms}"
    logInfo m!"verified {name}"

run_cmd auditModule "baseline/Attention.olean" [`Attention.Training.trainingRow,`Attention.Training.training_argument]
run_cmd auditModule "baseline/Training.olean" [`Attention.Training.Chain,`Attention.Training.chain_length,`Attention.Training.rowDependencies,`Attention.Training.one_hop_vs_chain,`Attention.Training.runRows,`Attention.Training.scheduled_row,`Attention.Training.parallel_shifted_multiHead,`Attention.Training.unshifted_leak,`Attention.Training.Chain.start,`Attention.Training.Chain.next]
run_cmd auditModule "baseline/AttentionMask.olean" [`Attention.causal_head,`Attention.projected_prefix,`Attention.multiHead,`Attention.multiHead_prefix,`Attention.RespectsPrefix,`Attention.compose_prefix,`Attention.shiftRight,`Attention.shifted_prediction]
run_cmd auditModule "baseline/AttentionWeights.olean" [`Attention.dot,`Attention.logit,`Attention.mass,`Attention.weight,`Attention.readout,`Attention.head,`Attention.mass_pos,`Attention.weights_sum_one,`Attention.readout_le,`Attention.readout_congr]
run_cmd auditModule "baseline/AttentionScale.olean" [`Attention.variance_factor,`Attention.sum_second_moment,`Attention.normalized_second_moment,`Attention.sum_centered,`Attention.scaled_moment_one]
run_cmd auditModule "baseline/AttentionPosition.olean" [`Attention.pe,`Attention.shiftPE,`Attention.pe_shift]
run_cmd auditModule "baseline/AttentionCounts.olean" [`Attention.head_dot_count,`Attention.mixing_count_lt,`Attention.reported_bleu_delta]
run_cmd auditModule "baseline/FlashRetrieve.olean" [`FlashRetrieve.skipFromPostings]
run_cmd auditModule "baseline/FlashBounds.olean" [`FlashRetrieve.eligible,`FlashRetrieve.blockBound,`FlashRetrieve.thresholdSafe,`FlashRetrieve.skipBlock]
run_cmd auditModule "baseline/FlashThresholds.olean" [`FlashRetrieve.staleRetains,`FlashRetrieve.localEligible,`FlashRetrieve.histogramSafe,`FlashRetrieve.raiseSafe]
run_cmd auditModule "baseline/FlashCosts.olean" [`FlashRetrieve.denseSmaller,`FlashRetrieve.quantizedSmaller,`FlashRetrieve.table2_bm25]
run_cmd auditModule "baseline/EvidenceNet.olean" [`EvidenceNet.traceableEvidence]
run_cmd auditModule "baseline/EvidenceRecords.olean" [`EvidenceNet.Record,`EvidenceNet.Record.inspectable,`EvidenceNet.RecordChecks,`EvidenceNet.resolveRecord]
run_cmd auditModule "baseline/EvidenceGraph.olean" [`EvidenceNet.Node,`EvidenceNet.Graph,`EvidenceNet.GraphChecks,`EvidenceNet.Walk,`EvidenceNet.walkEndsAtNode,`EvidenceNet.graphHitHasRecord]
run_cmd auditModule "baseline/EvidenceLookup.olean" [`EvidenceNet.TopHit,`EvidenceNet.rankedHitHasRecord,`EvidenceNet.reportedCoverageAndAudit,`EvidenceNet.reportedLookup,`EvidenceNet.reportedTopFive]
run_cmd auditModule "baseline/Draft.olean" [`P004.OnlineSoftmax.exp_rescale,`P004.OnlineSoftmax.online_normalizer_rescale]
run_cmd auditModule "baseline/Transfer.olean" [`RabeStaats.AttentionMerge.two_block_weighted_numerator]
run_cmd auditModule "baseline/FlashRow.olean" [`RabeStaats.AttentionMerge.merged_row_coordinate]

run_cmd do
  let env ← getEnv
  let mut locals := #[]
  for entry in env.header.moduleNames do
    if [`Attention,`AttentionCounts,`AttentionMask,`AttentionPosition,`AttentionScale,`AttentionWeights,`Draft,`EvidenceGraph,`EvidenceLookup,`EvidenceNet,`EvidenceRecords,`FlashBounds,`FlashCosts,`FlashRetrieve,`FlashRow,`FlashThresholds,`Training,`Transfer].contains entry then
      let some idx := env.getModuleIdx? entry | throwError "missing module"
      locals := locals ++ (env.header.moduleData[idx.toNat]!).constNames
  for n in locals do
    unless n.isInternal do
      let c ← getConstInfo n
      let refs := ((c.value?.map (·.getUsedConstants)).getD #[]) ++ c.type.getUsedConstants
      let uses := (refs.filter fun r => locals.contains r && !r.isInternal).toList.eraseDups
      unless uses.isEmpty do logInfo m!"uses {n} -> {uses}"
