import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Preferences.lean
/-! DPO (P014 p.4)：式 (5) 把奖励写成“策略项 + 只依赖提示 x 的共同基准 β·log Z(x)”，
Bradley–Terry 只用两个得分之差，故基准消去（式 (6) 的关键一步）。
以下均为该重参数化假设下的实数恒等式，不含偏好模型拟合或训练效果的断言。 -/

/-- 同一提示下的共同基准在相减时消去。 -/
theorem dpo_common_baseline (s₁ s₂ c : ℝ) :
    (s₁ + c) - (s₂ + c) = s₁ - s₂ := by
  ring

/-- 取 c = β·log Z(x)：式 (5) 的两奖励之差等于 β·(s₁ − s₂)，配分函数不出现。 -/
theorem dpo_partition_cancels (β logZ s₁ s₂ : ℝ) :
    (β * s₁ + β * logZ) - (β * s₂ + β * logZ) = β * (s₁ - s₂) := by
  ring

/-- logistic 函数 σ(t) = 1 / (1 + exp(−t))。 -/
noncomputable def sigmoid (t : ℝ) : ℝ := 1 / (1 + Real.exp (-t))

/-- 式 (6)：同一提示下两个 sigmoid 输入相等，故偏好概率与 log Z(x) 无关。 -/
theorem dpo_sigmoid_same_prompt (β logZ s₁ s₂ : ℝ) :
    sigmoid ((β * s₁ + β * logZ) - (β * s₂ + β * logZ)) = sigmoid (β * (s₁ - s₂)) := by
  rw [dpo_partition_cancels]

-- DpoLimits.lean
namespace DpoLimits

-- 论文 p.4 Theorem 1（式 2）在 β = 1 时的两偏导：∂L/∂x1 = −x2/(x1(x1+x2))，∂L/∂x2 = 1/(x1+x2)。
-- 以论文公式为前提（不重证求导），验证式 3 的有符号比率 = −x2/x1；x1,x2 为无量纲概率比，取正。
noncomputable def dpoPartialX1BetaOne (x1 x2 : ℝ) : ℝ :=
  -x2 / (x1 * (x1 + x2))

noncomputable def dpoPartialX2BetaOne (x1 x2 : ℝ) : ℝ :=
  1 / (x1 + x2)

theorem dpo_signed_ratio_beta_one (x1 x2 : ℝ) (hx1 : 0 < x1) (hx2 : 0 < x2) :
    dpoPartialX1BetaOne x1 x2 / dpoPartialX2BetaOne x1 x2 = -(x2 / x1) := by
  have hsum : 0 < x1 + x2 := add_pos hx1 hx2
  simp only [dpoPartialX1BetaOne, dpoPartialX2BetaOne]
  field_simp [ne_of_gt hx1, ne_of_gt hx2, ne_of_gt hsum] <;> ring

end DpoLimits

-- MiddleAgreement.lean
namespace MiddleAgreement

-- 论文 p.6 的 agreement 正则用总变差 D = (1/2)Σ_{z∈V}|p→(z|x<i) − p←(z|x>i)|（式 (1) 中权重 β = 0.1）。
-- 有限词表 V 上的严谨单项形式：概率为 ℝ，无额外缩放；两模型逐词预测相同时该总变差项为 0。

variable (V : Finset Nat) (forward backward : Nat → ℝ)

noncomputable def totalVariationOnVocab  : ℝ :=
  (∑ z ∈ V, |forward z - backward z|) / 2

theorem identical_predictions_give_zero_total_variation
    
    (hAgree : ∀ z ∈ V, forward z = backward z) :
    totalVariationOnVocab V forward backward = 0 := by
  simp_all [totalVariationOnVocab]



end MiddleAgreement

-- RlhfPenalty.lean
/-!
InstructGPT (P020), PDF p.9, Equation (2):
`objective(φ) = E_{(x,y)~D_{π^RL}}[ r_θ(x,y) - β log(π^RL_φ(y|x)/π^SFT(y|x)) ] + γ E_{x~D_pretrain}[log π^RL_φ(x)]`.

Boundary: a SINGLE fixed prompt `x` and completion `y`, i.e. the sampled per-token log-ratio
penalty inside the expectation, over the exact reals.  At `π^RL = π^SFT > 0` the sampled KL
penalty vanishes for every `β` while the reward term survives unchanged.  Nothing about
expectations, PPO, the pretraining mixture coefficient `γ`, or reward-model training.
-/

namespace RlhfPenaltyP020

/-- The reward-plus-KL-penalty summand of Eq. (2) at one `(x, y)`. -/
noncomputable def sampleObjective (β r pRL pSFT : ℝ) : ℝ :=
  r - β * Real.log (pRL / pSFT)

/-- Eq. (2) at `π^RL = π^SFT > 0`: the log-ratio is `0`, so the sampled KL penalty is zero
and the summand equals the reward-model score `r`. -/
theorem sampleObjective_at_sft (β r p : ℝ) (hp : 0 < p) :
    Real.log (p / p) = 0 ∧ sampleObjective β r p p = r := by
  simp [sampleObjective]

end RlhfPenaltyP020

-- TrustReference.lean


-- 论文 p.5 式 (8)：π_ref ← sg(α π_θ + (1 − α) π_ref^prev)，α ∈ [0,1]，每个优化步执行一次（图 3 中）。
-- 这里是单个参数坐标上的实数恒等式（不是分布混合）：新参考与旧参考坐标之差 = α × (当前策略坐标 − 旧参考坐标)。
theorem TrustReference.soft_update_coordinate_shift (α currentParam oldRefParam : ℝ) :
    (α * currentParam + (1 - α) * oldRefParam) - oldRefParam
      = α * (currentParam - oldRefParam) := by
  ring


-- SafePreference.lean
namespace SafePreference

-- 论文 p.3 §2 Safe RL：CMDP 的约束集 C = {(c_i, b_i)}，可行策略集 Π_C = ∩_i {π | J^{c_i}(π) ≤ b_i}。
-- 保留期望折扣代价语义：把 J^{c_i} 抽象为策略上的实值函数；预算逐约束收紧后可行集单调收缩（包含关系）。

variable (numConstraints : Nat) (costReturn : Nat → Policy → ℝ)

def feasiblePolicies 
    (budget : Nat → ℝ) (P : Policy) : Prop :=
  ∀ i, i < numConstraints → costReturn i P ≤ budget i

theorem tighter_budgets_shrink_feasible_set
    (tightBudget looseBudget : Nat → ℝ)
    (hTight : ∀ i, i < numConstraints → tightBudget i ≤ looseBudget i) :
    ∀ P : Policy, feasiblePolicies numConstraints costReturn tightBudget P →
      feasiblePolicies numConstraints costReturn looseBudget P := by
  intro P hP i hi
  exact le_trans (hP i hi) (hTight i hi)



end SafePreference

-- PpoRatio.lean
namespace PpoRatio

-- 论文 p.7 式 (15)：L = E[min(r Â, clip(r, 1 − ε, 1 + ε) Â)]，r 为新旧策略概率比（无量纲），ε 为裁剪超参。
-- 局部推论（去掉期望，逐样本）：Â > 0 且 r ≥ 1 + ε 时裁剪支胜出，目标值饱和为 (1 + ε)Â，与 r 再增大无关。
noncomputable def clippedSurrogate (ratio advantage ε : ℝ) : ℝ :=
  min (ratio * advantage) ((max (1 - ε) (min (1 + ε) ratio)) * advantage)

theorem positive_advantage_saturates_above_clip (ratio advantage ε : ℝ)
    (hAdv : 0 < advantage) (hε : 0 ≤ ε) (hRatio : 1 + ε ≤ ratio) :
    clippedSurrogate ratio advantage ε = (1 + ε) * advantage := by
  have hClip : max (1 - ε) (min (1 + ε) ratio) = 1 + ε := by
    rw [min_eq_left hRatio]
    exact max_eq_right (by linarith)
  simp only [clippedSurrogate, hClip]
  exact min_eq_right (mul_le_mul_of_nonneg_right hRatio (le_of_lt hAdv))

end PpoRatio

-- PairPreference.lean
/- Source: preference-modeling report (P157), PDF p.14-15, Section 3.1, Eq. (3.1):
   L_PM = log(1 + e^(r_bad - r_good)), where the value head scores completions of one
   prompt.  Scope: invariance of this real pairwise loss under adding a common
   prompt-level baseline to both scores.  The cancellation of the baseline in the score
   difference is exactly the project lemma Preferences.dpo_common_baseline. -/

namespace PairPreference

/-- The per-pair preference loss of Eq. (3.1). -/
noncomputable def prefLoss (rGood rBad : ℝ) : ℝ :=
  Real.log (1 + Real.exp (rBad - rGood))

/-- Adding the same prompt-level baseline to both scores leaves the loss unchanged:
    the baseline cancels in r_bad - r_good inside log(1 + exp(-)). -/
theorem prefLoss_common_baseline_invariant (rGood rBad b : ℝ) :
    prefLoss (rGood + b) (rBad + b) = prefLoss rGood rBad := by
  simp only [prefLoss, dpo_common_baseline rBad rGood b]

end PairPreference

-- SimShared.lean


/-- 式 (3)(4)(6)（论文公式）：w、l 为长度归一奖励（长度非空），γ 为原文 margin。
代数推论（非 SimPO 原算法步骤）：两奖励各加同一提示基准 c 后归一分差 logit 不变。 -/
theorem SimPO.logit_common_baseline (β γ c Sw Sl : ℝ) (lw ll : ℕ) (hw : lw ≠ 0) (hl : ll ≠ 0) :
    let w := β * Sw / (lw : ℝ)
    let l := β * Sl / (ll : ℝ)
    (w + c) - (l + c) - γ = w - l - γ := by
  simp only [dpo_common_baseline]


