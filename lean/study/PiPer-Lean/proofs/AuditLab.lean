import Risk
import RiskRoutes
import Envelope
import KernelLine
import Project
import SignalProfiles
import Subgrid
import GridFirst
import GridSecond
import GridThird
import AllProfiles
import ComplexCorrection
import ComplexRecovery
import PaperA9
import RiskSharp
import GramFrontier
import EdgeGeometry
import ComplexEdge
import Wide
import Dimensions
import Repair
import GraphExtension
import TwoSides
import MinSignature
import Neighbors
import PlaneBase
import PlaneLower
import PlaneSquare
import NetClauses
import NoiseRows
import NoiseGrowth
import PageTen
import PaperCovers
import TranslationBank
import Probes
import Questions
import Readback
import Reading
import SmallBank
import TwoColumns
import UniquenessTest
open Lean Elab Command
run_cmd do
  for name in [`PaperLab.tail, `PaperLab.split, `PaperLab.payTail, `PaperLab.residual, `PaperLab.zero, `PaperLab.guarantee, `PaperLab.viaGram, `PaperLab.two_le_one, `PaperLab.viaGlobal, `PaperLab.viaSingle, `PaperLab.singleExact, `PaperLab.scaleNorm, `PaperLab.triangle, `PaperLab.scaleTail, `PaperLab.addTail, `PaperLab.buildFunctional, `PaperLab.priceInside, `PaperLab.priceOutside, `PaperLab.nearIff, `PaperLab.line.param, `PaperLab.line.support, `PaperLab.line.lower, `PaperLab.line.distinguish, `PaperLab.line.scalePrice, `PaperLab.line.allWeak, `PaperLab.line.allStrict, `PaperLab.line.scaleSlope, `PaperLab.line.localWeak, `PaperLab.line.localStrict, `PaperLab.line.fit, `PaperLab.line.control, `PaperLab.Project.eval, `PaperLab.Project.kernel, `PaperLab.Project.innerCol, `PaperLab.Project.onOne, `PaperLab.Project.offOne, `PaperLab.Project.gramOne, `PaperLab.Grid.suppOne, `PaperLab.Grid.suppTwo, `PaperLab.Grid.kernel] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "not a theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "unexpected axioms {name} {ax}"
    IO.println s!"VALID {name} {ax}"
run_cmd do
  for name in [`PaperLab.Grid.badW, `PaperLab.Grid.singleV, `PaperLab.Grid.singleB, `PaperLab.Grid.doubleData, `PaperLab.Grid.doubleCase, `PaperLab.Grid.singleton, `PaperLab.Grid.mass, `PaperLab.Grid.counted, `PaperLab.Grid.checkOne, `PaperLab.Grid.peak, `PaperLab.Grid.firstRow, `PaperLab.Grid.secondRow, `PaperLab.Grid.thirdRow, `PaperLab.Grid.row82, `PaperLab.Grid.row87, `PaperLab.Grid.row90, `PaperLab.Grid.row95, `PaperLab.Grid.row114, `PaperLab.Grid.row119, `PaperLab.Grid.row122, `PaperLab.Grid.row127, `PaperLab.Grid.row247, `PaperLab.Grid.row255, `PaperLab.Grid.row0, `PaperLab.Grid.row2, `PaperLab.Grid.row7, `PaperLab.Grid.row8, `PaperLab.Grid.row10, `PaperLab.Grid.row15, `PaperLab.Grid.row16, `PaperLab.Grid.row18, `PaperLab.Grid.row23, `PaperLab.Grid.row24, `PaperLab.Grid.row26, `PaperLab.Grid.row31, `PaperLab.Grid.row48, `PaperLab.Grid.row50, `PaperLab.Grid.row55, `PaperLab.Grid.row56, `PaperLab.Grid.row58] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "not a theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "unexpected axioms {name} {ax}"
    IO.println s!"VALID {name} {ax}"
run_cmd do
  for name in [`PaperLab.Grid.row63, `PaperLab.Grid.row4, `PaperLab.Grid.row6, `PaperLab.Grid.row20, `PaperLab.Grid.row22, `PaperLab.Grid.row52, `PaperLab.Grid.row54, `PaperLab.Grid.validLaw, `PaperLab.Grid.catalogue, `PaperLab.Grid.compress, `PaperLab.Grid.atIndex, `PaperLab.Grid.enumerate, `PaperLab.Grid.asExample, `PaperLab.Grid.witness, `PaperLab.Grid.fullRealization, `PaperLab.Grid.decideAll, `PaperLab.ComplexCert.estimate, `PaperLab.ComplexCert.conjugate, `PaperLab.ComplexCert.correction, `PaperLab.ComplexCert.exactRow, `PaperLab.ComplexCert.phaseValue, `PaperLab.ComplexCert.phaseNorm, `PaperLab.ComplexCert.dualValue, `PaperLab.ComplexCert.sameInput, `PaperLab.ComplexCert.pins, `PaperLab.ComplexCert.recover, `PaperLab.ComplexCert.blockLemma, `PaperLab.ComplexCert.wider, `PaperLab.ComplexCert.injectSupport, `PaperLab.ComplexCert.inverseTranslation, `PaperLab.ComplexCert.realPhase, `PaperLab.ComplexCert.translateCert, `PaperLab.ComplexCert.lemmaA9, `PaperLab.Threshold.size, `PaperLab.Threshold.coefficient, `PaperLab.Threshold.edge, `PaperLab.Threshold.sharp, `PaperLab.Threshold.half, `PaperLab.Threshold.alphaNZ, `PaperLab.Threshold.gramEntry] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "not a theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "unexpected axioms {name} {ax}"
    IO.println s!"VALID {name} {ax}"
run_cmd do
  for name in [`PaperLab.Threshold.gramSupport, `PaperLab.Threshold.edgeCross, `PaperLab.Threshold.gramEdge, `PaperLab.Threshold.gramSharp, `PaperLab.Edge.last, `PaperLab.Edge.insideEntry, `PaperLab.Edge.good, `PaperLab.Edge.outsideEntry, `PaperLab.Edge.off, `PaperLab.Edge.seen, `PaperLab.Edge.tie, `PaperLab.Edge.reads, `PaperLab.Edge.affordable, `PaperLab.Edge.shape, `PaperLab.Edge.sharp, `PaperLab.Precise.card, `PaperLab.Precise.sums, `PaperLab.Precise.coefficients, `PaperLab.Precise.border, `PaperLab.Precise.distortion, `PaperLab.Precise.free, `PaperLab.Precise.empty, `PaperLab.Precise.many, `PaperLab.Precise.singleton, `PaperLab.Precise.arbitrary, `PaperLab.Repair.fromRows, `PaperLab.Repair.extend, `PaperLab.Repair.toRows, `PaperLab.Repair.equivalence, `PaperLab.Repair.viaGram, `PaperLab.Repair.risky, `PaperLab.Noise.hom, `PaperLab.Noise.subadd, `PaperLab.Noise.decompose, `PaperLab.Meta.factorization, `PaperLab.Meta.disjointSteps, `PaperLab.Meta.visit, `PaperLab.Meta.existsStep, `PaperLab.Meta.hits, `PaperLab.Meta.required] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "not a theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "unexpected axioms {name} {ax}"
    IO.println s!"VALID {name} {ax}"
run_cmd do
  for name in [`PaperLab.Meta.works, `PaperLab.Meta.selectStep, `PaperLab.Meta.bound, `PaperLab.Meta.sharp, `PaperLab.Meta.minimum, `PaperLab.Neighbors.reverseNames, `PaperLab.Neighbors.shared24, `PaperLab.Neighbors.otherEndpoint, `PaperLab.Neighbors.differentValue, `PaperLab.Neighbors.atMostOne, `PaperLab.Neighbors.sumCase, `PaperLab.Neighbors.openDomain, `PaperLab.Plane.dimension, `PaperLab.Plane.sqA, `PaperLab.Plane.pos, `PaperLab.Plane.low, `PaperLab.Plane.high, `PaperLab.Plane.length, `PaperLab.Plane.inBall, `PaperLab.Plane.reverseScale, `PaperLab.Plane.zeroDenom, `PaperLab.Plane.small, `PaperLab.Plane.budget, `PaperLab.Plane.dotVal, `PaperLab.Plane.achieves, `PaperLab.Plane.rotate, `PaperLab.Plane.uniqueAxis, `PaperLab.Plane.four, `PaperLab.Plane.upper, `PaperLab.Plane.corner, `PaperLab.Plane.points, `PaperLab.Plane.sidePrice, `PaperLab.Plane.coversOne, `PaperLab.Plane.interp, `PaperLab.Plane.lineSegment, `PaperLab.Plane.contains, `PaperLab.Plane.budgetOk, `PaperLab.Plane.exactPlane, `PaperLab.Plane.sphereOK, `PaperLab.Plane.bothPlane] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "not a theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "unexpected axioms {name} {ax}"
    IO.println s!"VALID {name} {ax}"
run_cmd do
  for name in [`PaperLab.Plane.endpoints, `PaperLab.Plane.exactLine, `PaperLab.Plane.separates, `PaperLab.Noise.expands, `PaperLab.Noise.priced, `PaperLab.Noise.inverse, `PaperLab.Noise.rowIff, `PaperLab.Noise.priceIff, `PaperLab.Noise.evaluate, `PaperLab.Noise.fromCertificate, `PaperLab.Noise.tangent, `PaperLab.Noise.exactGrowth, `PaperLab.Noise.trade, `PaperLab.Noise.repaired, `PaperLab.Noise.tailError, `PaperLab.Noise.supportError, `PaperLab.PageTen.identityFails, `PaperLab.PageTen.signFails, `PaperLab.PageTen.proper, `PaperLab.PageTen.lower, `PaperLab.PageTen.repair, `PaperLab.Plane.unionIff, `PaperLab.Plane.relax, `PaperLab.Plane.literalPlane, `PaperLab.Plane.literalLine, `PaperLab.Plane.literalSphere, `PaperLab.Meta.extract, `PaperLab.Meta.detect, `PaperLab.Meta.comparison, `PaperLab.Meta.uniqueLeast, `PaperLab.Probes.allBits, `PaperLab.Probes.recover, `PaperLab.Probes.indexForm, `PaperLab.Probes.finite, `PaperLab.Probes.slots, `PaperLab.Probes.avoiding, `PaperLab.Grid.Strategy.member, `PaperLab.Grid.Strategy.sizeBound, `PaperLab.Grid.Strategy.needSix, `PaperLab.Grid.Strategy.six] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "not a theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "unexpected axioms {name} {ax}"
    IO.println s!"VALID {name} {ax}"
run_cmd do
  for name in [`PaperLab.Grid.Strategy.anyTest, `PaperLab.Grid.neighbors, `PaperLab.Grid.staticNeedsAll, `PaperLab.Readback.source2149, `PaperLab.Readback.transpose2149, `PaperLab.Readback.soft03, `PaperLab.Readback.two05, `PaperLab.Readback.two04, `PaperLab.Readback.direction1927, `PaperLab.Readback.separate4584, `PaperLab.Readback.orderOne, `PaperLab.Reading.reduction, `PaperLab.Reading.more, `PaperLab.Reading.static, `PaperLab.Probes.heads, `PaperLab.Probes.characterization, `PaperLab.Probes.selected, `PaperLab.Probes.allKept, `PaperLab.Probes.identity, `PaperLab.Probes.count, `PaperLab.Probes.optimal, `PaperLab.Probes.compareActual, `PaperLab.Probes.nineMiss, `PaperLab.Pair.reads, `PaperLab.Pair.support, `PaperLab.Pair.size, `PaperLab.Pair.trash, `PaperLab.Pair.act, `PaperLab.Pair.constants, `PaperLab.Pair.feasible, `PaperLab.Pair.competitor, `PaperLab.Pair.attained, `PaperLab.Focus.characterization, `PaperLab.Focus.enumeration, `PaperLab.Focus.listed, `PaperLab.Focus.panel_eq, `PaperLab.Focus.optimal, `PaperLab.Focus.diff, `PaperLab.Focus.equivalent, `PaperLab.Focus.result_equiv] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "not a theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "unexpected axioms {name} {ax}"
    IO.println s!"VALID {name} {ax}"
run_cmd do
  for name in [`PaperLab.Focus.checkResult, `PaperLab.Focus.essential] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "not a theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "unexpected axioms {name} {ax}"
    IO.println s!"VALID {name} {ax}"
