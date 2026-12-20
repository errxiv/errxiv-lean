import Mathlib.Analysis.SpecialFunctions.Exp

-- SelfAlignment.lean
/- Source: SELF-ALIGN / Dromedary (P196), PDF p.2, Figure 1 and the accompanying text on
   the seed prompt pool: "195 seed prompts", made of "175 seed prompts ... plus 20
   topic-specific prompts".  Scope: only this seed pool.  The general seeds and the
   topic-specific seeds are disjoint index sets of sizes 175 and 20, so the pool has
   exactly 195 prompts; no other supervision quantity is involved. -/


/-- The disjoint general and topic-specific seed blocks give a 195-prompt seed pool. -/
theorem SelfAlignment.seedPool_size (general topic : Finset Nat)
    (h : Disjoint general topic) (hg : general.card = 175) (ht : topic.card = 20) :
    (general ∪ topic).card = 195 := by
  simp_all


-- DomainMix.lean
/- Source: DoReMi (P342), PDF p.4, Algorithm 1, line
   "alpha_t <- (1 - c) * alpha'_t[i] / sum_j alpha'_t[j] + c * u" with u = (1/k) * 1 and
   c in [0,1].  Scope: that renormalise-and-smooth line, with w already the normalised
   reweighted domain weights (sum w = 1), so the update is (1 - c) * w i + c * u i.
   With u constant 1/k and sum u = 1, the smoothed weights sum to 1 and every domain
   keeps at least c * u i, which is the uniform floor c/k. -/

namespace DomainMix

/-- The smoothing update of Algorithm 1 on normalised domain weights. -/
def smooth {k : Type*} [Fintype k] (c : ℝ) (w u : k → ℝ) (i : k) : ℝ :=
  (1 - c) * w i + c * u i

/-- Smoothing preserves normalisation and leaves every domain at least c * u i = c/k. -/
theorem smooth_normalised_with_floor (k : Type*) [Fintype k]
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (w u : k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i : k, w i = 1) (husum : ∑ i : k, u i = 1) :
    (∑ i : k, smooth c w u i = 1)
      ∧ (∀ i : k, c * u i ≤ smooth c w u i) := by
  refine ⟨?_, ?_⟩
  · simp only [smooth, Finset.sum_add_distrib, ← Finset.mul_sum, hwsum, husum]
    ring
  · intro i
    simp only [smooth]
    have h1 : (0 : ℝ) ≤ 1 - c := by linarith
    exact le_add_of_nonneg_left (mul_nonneg h1 (hw i))

end DomainMix

-- FlanMixture.lean
/- Source: Flan mixture ablation (P149), PDF p.8, Table 2, rows All (Equal), All - CoT and
   All (Weighted), columns CoT and MMLU.  Values are integers in tenths of a point
   (41.4 -> 414).  Scope: the drop caused by leaving out the CoT mixture on both metrics,
   and the fact that reweighting helps MMLU but not CoT. -/

namespace FlanMixture

/-- All (Equal), CoT column: 41.4. -/
def allEqualCoT : ℕ := 414

/-- All (Equal), MMLU column: 47.3. -/
def allEqualMMLU : ℕ := 473

/-- All - CoT, CoT column: 29.1. -/
def minusCoTCoT : ℕ := 291

/-- All - CoT, MMLU column: 46.8. -/
def minusCoTMMLU : ℕ := 468

/-- All (Weighted), CoT column: 40.1. -/
def weightedCoT : ℕ := 401

/-- All (Weighted), MMLU column: 48.1. -/
def weightedMMLU : ℕ := 481

/-- Removing the CoT mixture costs 123 tenths on CoT but only 5 on MMLU; the weighted
    mixture gains 8 tenths on MMLU yet loses 13 tenths on CoT versus equal weights. -/
theorem cot_ablation_and_weighting :
    allEqualCoT - minusCoTCoT = 123
      ∧ allEqualMMLU - minusCoTMMLU = 5
      ∧ weightedMMLU - allEqualMMLU = 8
      ∧ allEqualCoT - weightedCoT = 13 := by
  simp [allEqualCoT, allEqualMMLU, minusCoTCoT, minusCoTMMLU, weightedCoT, weightedMMLU]

end FlanMixture

-- FlippedLabels.lean
/- Source: "Larger language models do in-context learning differently" (P026), PDF p.4,
   Section 3 and Figure 2 caption: evaluation ground-truth labels are not flipped, so a
   model that perfectly flips its binary predictions turns every hit into a miss and
   vice versa.  Scope: that complementarity in aggregate, for a list whose entries record
   per-sample correctness (true = correct).  Core Nat/Bool only, no imports. -/

namespace FlippedLabels

/-- Number of correct predictions in a list of per-sample correctness evidence. -/
def correctCount : List Bool → Nat
  | [] => 0
  | true :: rest => correctCount rest + 1
  | false :: rest => correctCount rest

/-- Correct counts before and after flipping every binary prediction add up to the
    number of evaluation samples. -/
theorem correctCount_add_map_not (xs : List Bool) :
    correctCount xs + correctCount (xs.map Bool.not) = xs.length := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
      cases b <;> simp only [List.map_cons, Bool.not_false, Bool.not_true,
        List.length_cons, correctCount] <;> omega

end FlippedLabels

-- TreePolicy.lean
/- Source: ToT policy-gradient paper (P125), PDF p.6, Algorithm 1, line 6: on an even
   epoch update the controller policy, otherwise the prompter policy, "update the
   selected policy only, fix the other".  Scope: that schedule, with the state abstracted
   to two components and the updates to two independent functions f and g (REINFORCE,
   rewards and the training set are abstracted away).  Core Nat only, no imports. -/

namespace TreePolicy

/-- Trainable state: controller policy and prompter policy. -/
structure TwoPolicy (C P : Type) where
  controller : C
  prompter : P

/-- Line 6: even epochs apply f to the controller, odd epochs apply g to the prompter. -/
def epochStep {C P : Type} (f : C → C) (g : P → P) (epoch : Nat)
    (s : TwoPolicy C P) : TwoPolicy C P :=
  if epoch % 2 = 0 then
    TwoPolicy.mk (f s.controller) s.prompter
  else
    TwoPolicy.mk s.controller (g s.prompter)

/-- Run n consecutive epochs starting at epoch `start`. -/
def runEpochs {C P : Type} (f : C → C) (g : P → P) :
    Nat → Nat → TwoPolicy C P → TwoPolicy C P
  | 0, _, s => s
  | n + 1, start, s => runEpochs f g n (start + 1) (epochStep f g start s)

/-- Over any two adjacent epochs each component is updated exactly once by its own
    update function, regardless of the parity of the starting epoch. -/
theorem two_adjacent_epochs_update_each_once {C P : Type} (f : C → C) (g : P → P)
    (start : Nat) (s : TwoPolicy C P) :
    runEpochs f g 2 start s = TwoPolicy.mk (f s.controller) (g s.prompter) := by
  change epochStep f g (start + 1) (epochStep f g start s) = _
  by_cases h : start % 2 = 0
  · simp [epochStep, h, show (start + 1) % 2 ≠ 0 by omega]
  · simp [epochStep, h, show (start + 1) % 2 = 0 by omega]

end TreePolicy

-- CotVoting.lean


-- 论文 p.7 §4.3.4 的 SC（Wang et al., 2023m）对多次采样答案做多数投票；图 7 为 3 次采样、2/3 一致。
-- 一般性质（纯计数，单位为“票数”）：若某答案票数严格超过其余各答案票数之和，则任一其他答案票数严格更少。
theorem CotVoting.strict_majority_beats_every_other_answer
    (correctVotes otherVotes restVotes : Nat)
    (hMajority : otherVotes + restVotes < correctVotes) :
    otherVotes < correctVotes := by
  omega


-- MixedPrecision.lean
/-!
Mixed Precision Training (P204), PDF p.4: "Weight gradients must be unscaled before weight
update to maintain the update magnitudes as in FP32 training.  It is simplest to perform
this unscaling right after the backward pass but before gradient clipping or any other
gradient-related computations."

Boundary: ideal real gradients and a real scaling factor `S`.  Loss scaling multiplies every
gradient by `S` (chain rule); unscaling before the weight update reproduces the FP32 SGD
update exactly.  Algebraically `S ≠ 0` suffices; the paper's loss-scaling reading is `S > 0`
(constant factors from 8 to 32K).  Nothing about FP16 representability, underflow, rounding
error, or the ordering of clipping is claimed or proved here.
-/

namespace MixedPrecisionP204

/-- One SGD step with learning rate `η` on the gradient actually used. -/
noncomputable def sgdUpdate (w η g : ℝ) : ℝ := w - η * g

/-- Scale the gradient by `S` in the backward pass, then unscale by `S` before the update. -/
noncomputable def scaledUnscaledUpdate (w η g S : ℝ) : ℝ := sgdUpdate w η (S * g / S)

/-- p.4: scaling and then unscaling before the weight update leaves the SGD update exactly
as in FP32. -/
theorem loss_scaling_update_invariant (w η g S : ℝ) (hS : S ≠ 0) :
    scaledUnscaledUpdate w η g S = sgdUpdate w η g := by
  simp_all [scaledUnscaledUpdate, sgdUpdate]

end MixedPrecisionP204

-- DiverseBeam.lean
/-!
Diverse Beam Search (P096), PDF p.4, Equation (3) and Algorithm 1 line 5: the
augmented search objective `Θ(y) + Σ_{h<g} λ_g ∆(y, Y^h_{[t]})`.

Boundary: two candidate continuations of one group at one time step, previous groups fixed,
over the exact reals.  `Θ` is the joint log-score and `d` the already-accumulated diversity
term `Σ_{h<g} ∆(·, Y^h)`, so the augmented score is `Θ + λ * d`.  With the paper's convention
(`∆` a dissimilarity, hence a bonus for differing, and `λ ≥ 0`), a raw log-score advantage
strictly smaller than the `λ`-weighted diversity advantage makes the other candidate win the
augmented comparison.  The identity is linear, so it holds for any real `λ`.  No claim about
beam widths, the dictionary-wide argmax, or the `T + G` parallel schedule.
-/

namespace DiverseBeamP096

/-- Algorithm 1, line 5: augment a joint log-score by the `λ`-weighted diversity term
accumulated against the previously optimized groups. -/
noncomputable def augmented (Θ d lam : ℝ) : ℝ := Θ + lam * d

/-- p.4, Eq. (3): if candidate `a`'s raw log-score advantage over `b` is smaller than `b`'s
`λ`-weighted diversity advantage, then `b` overtakes `a` in the augmented ranking. -/
theorem rerank_of_diversity_dominates (Θa Θb da db lam : ℝ)
    (h : Θa - Θb < lam * (db - da)) :
    augmented Θa da lam < augmented Θb db lam := by
  simp only [augmented]
  linarith [mul_sub lam db da]

end DiverseBeamP096

-- ToolLanguage.lean
namespace ToolLanguage

-- P338 物理页3：TALM 自博弈每例最多生成 N=600 条工具使用序列，评测时改用 4 束 beam 解码只输出 1 条。
-- 计数单位为“条/例”，保留集是生成候选集的子集，故其规模不超过生成数，也不超过原文上限 600。
def talmCandidateCapPerExample : Nat := 600

theorem talm_retained_within_candidate_cap
    (generated retained : Nat)
    (hCap : generated ≤ talmCandidateCapPerExample)
    (hFilter : retained ≤ generated) :
    retained ≤ 600 :=
  Nat.le_trans hFilter hCap

end ToolLanguage

-- DiffusionSurvey.lean
namespace DiffusionSurvey

-- 论文 p.12“Model Formulations”段：DDPM 前向为马尔可夫链，由转移核逐步加噪。
-- 两状态核抽象（概率为无量纲实数，每行和为 1）：连续两步复合核的行和仍为 1，只声明核组合推论。
structure TwoStateKernel where
  p00 : ℝ
  p01 : ℝ
  p10 : ℝ
  p11 : ℝ
  row0 : p00 + p01 = 1
  row1 : p10 + p11 = 1

variable (k : TwoStateKernel)


def twoStepFrom0To0  : ℝ := k.p00 * k.p00 + k.p01 * k.p10

def twoStepFrom0To1  : ℝ := k.p00 * k.p01 + k.p01 * k.p11

theorem two_step_row_sum_is_one  :
    twoStepFrom0To0 k + twoStepFrom0To1 k = 1 := by
  have hFactor :
      twoStepFrom0To0 k + twoStepFrom0To1 k
        = k.p00 * (k.p00 + k.p01) + k.p01 * (k.p10 + k.p11) := by
    simp only [twoStepFrom0To0, twoStepFrom0To1]
    ring
  rw [hFactor, k.row0, k.row1]
  simpa only [mul_one] using k.row0



end DiffusionSurvey

-- VerifyMath.lean
namespace VerifyMath

-- 论文 p.7 §4.2：verifier 对每个候选解输出“正确概率”分，测试时按分搜索取最高者。
-- 离散打分模型：分值用 Int 千分比刻度（0–1000 对应概率 0–1）；以已有最优分 best 为初值，加入新候选后取 max，
-- 故最优分单调不减（负分不会被空表约定人为抬成 0）；此结论与正确率无关。
def bestAfterNewCandidate (best newScore : Int) : Int :=
  max best newScore

theorem adding_candidate_does_not_lower_best_score (best newScore : Int) :
    best ≤ bestAfterNewCandidate best newScore := by
  simp [bestAfterNewCandidate]

end VerifyMath

-- MetaGradient.lean


-- 论文 p.4 式 (13)：松弛线性注意力下 FeFT(q) = (W_ZSL + ΔW_FT) q，ICL 对应 (W_ZSL + ΔW_ICL) q。
-- 标量简化假设（单头、单维、去掉 X Xᵀ 与投影矩阵结构）：两路输出之差 = 两种更新量之差乘同一查询 q。
theorem MetaGradient.icl_ft_output_gap_scalar (wZsl deltaIcl deltaFt q : Int) :
    (wZsl + deltaIcl) * q - (wZsl + deltaFt) * q = (deltaIcl - deltaFt) * q := by
  ring


-- FastExperts.lean
namespace FastExperts

open BigOperators

-- FastMoE 论文印刷页 3 的 Algorithm 1：输出 y 只对被路由选中的专家累加 score_i * E_i(x)，门控权重记为任意 w。
-- 故对任意有限路由集合 S，只要两组专家输出在 S 上逐点相等，加权和就相等；S 之外的专家（含未选中者）不影响该层输出。

theorem routedWeightedSumCongr {ι : Type} (S : Finset ι) (w : ι → ℝ)
    (expertOutput₁ expertOutput₂ : ι → ℝ)
    (hagree : ∀ i ∈ S, expertOutput₁ i = expertOutput₂ i) :
    ∑ i ∈ S, w i * expertOutput₁ i = ∑ i ∈ S, w i * expertOutput₂ i := by
  simp_all

end FastExperts

-- ContextLearn.lean


-- 论文 p.7 承接 p.6 Theorem 1：确定性 margin 不等式 △pred > △orig/2 + c1^2 − 1（c1 为似然比常数，0 ≤ c1 ≤ 1）。
-- 这里只做该不等式的代数误差推论：若 c1^2 ≥ 1 − ε，则 △pred > △orig/2 − ε；不重证概率 1 − δ 与样本量 m_D̃ 部分。
theorem ContextLearn.margin_loss_at_most_epsilon (origMargin predMargin c1 ε : ℝ)
    (hc1nonneg : 0 ≤ c1) (hc1le : c1 ≤ 1)
    (hTheorem1 : origMargin / 2 + (c1 ^ 2 - 1) < predMargin)
    (hSqClose : 1 - ε ≤ c1 ^ 2) :
    origMargin / 2 - ε < predMargin := by
  linarith


-- CodexMath.lean
-- p.12 Table 3（MIT 18.01 第 1 题）原函数 f(x) = x + |x|，绘图代码在 [-10, 10] 上取 100 个等距点（无量纲坐标）。
-- 在实数上核验分段结论：x ≥ 0 时 f(x) = 2x（斜率 2），x < 0 时 f(x) = 0，故 GPT-3 所称“斜率 1 的直线”不成立。
namespace CodexMath

/-- 原题函数 f(x) = x + |x|，定义在实数上。 -/
noncomputable def sketchFunction (x : ℝ) : ℝ :=
  x + |x|

theorem sketchFunction_nonneg_and_neg_branches (x : ℝ) :
    (0 ≤ x → sketchFunction x = 2 * x) ∧ (x < 0 → sketchFunction x = 0) := by
  constructor
  · intro hx
    simp only [sketchFunction, abs_of_nonneg hx]
    ring
  · intro hx
    simp only [sketchFunction, abs_of_neg hx]
    ring

end CodexMath

-- HelpfulHarmless.lean
-- p.7 Figure 4 caption：静态偏好数据集按 50:50 切分，两半各训一个 PM（train PM / test PM），RLHF 只对 train PM 优化。
-- 只核验划分设计：总量 2n 条、两半各 n 条且不相交时，任一条比较样本不可能同时落入两个 PM 的训练半集。


/-- 等量不相交切分下，每半 n 条，且不存在同时属于 train 半与 test 半的样本。 -/
theorem HelpfulHarmless.fiftyFiftyPreferenceSplitDisjoint {α : Type*} (n : Nat)
    (trainHalf testHalf : Finset α)
    (hcard : trainHalf.card + testHalf.card = 2 * n)
    (heq : trainHalf.card = testHalf.card)
    (hdisj : Disjoint trainHalf testHalf) :
    trainHalf.card = n ∧ testHalf.card = n ∧
      ¬ ∃ x : α, x ∈ trainHalf ∧ x ∈ testHalf := by
  refine ⟨by omega, by omega, ?_⟩
  rintro ⟨x, hxTrain, hxTest⟩
  exact Finset.disjoint_left.mp hdisj hxTrain hxTest


-- HindsightMask.lean


-- P034 物理页4：CoH 用 1_{O(x)} 把 hindsight feedback 位置的损失置零，非反馈输出位置构成有限集 S（指示值 1）。
-- 固定逐位置损失后，只要两个损失函数在 S 上逐点相等，S 上的损失和就相同；此处取权重恒为 1，调用项目引理。
theorem HindsightMask.coh_nonfeedback_loss_sum_congr
    {ι : Type} (S : Finset ι) (tokenLoss₁ tokenLoss₂ : ι → ℝ)
    (hagree : ∀ i ∈ S, tokenLoss₁ i = tokenLoss₂ i) :
    ∑ i ∈ S, tokenLoss₁ i = ∑ i ∈ S, tokenLoss₂ i := by
  simpa using FastExperts.routedWeightedSumCongr S (fun _ => (1 : ℝ)) tokenLoss₁ tokenLoss₂ hagree


