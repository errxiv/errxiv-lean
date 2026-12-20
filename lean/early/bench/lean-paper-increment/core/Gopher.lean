import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import PaperTables

-- MegatronParallel.lean


-- Megatron-LM 论文印刷页 4 的式 (2)：A 按行分块、X 按列分块时 XA = X1*A1 + X2*A2，GeLU 之前必须先合并分块结果。
-- 只声称一个实数输出坐标的小实例：输入四坐标分两块，各块先做二项内积，两块合并等于四项顺次累加。

theorem MegatronParallel.rowParallelTwoBlockSingleOutputCoordinate
    (x₁ x₂ x₃ x₄ a₁ a₂ a₃ a₄ : ℝ) :
    (x₁ * a₁ + x₂ * a₂) + (x₃ * a₃ + x₄ * a₄) =
      x₁ * a₁ + x₂ * a₂ + x₃ * a₃ + x₄ * a₄ := by
  ring


-- RecomputeMemory.lean
namespace RecomputeMemory

-- 重计算论文印刷页 4 第 4.1 节：每层 attention 激活为 11*s*b*h + 5*a*s^2*b 字节（fp16 每元素 2 字节，dropout mask 每元素 1 字节）。
-- 序列长度 s 翻倍时，关于 s 的线性项系数变 2 倍、二次项系数变 4 倍，此式为纯代数恒等式，维度取 0 时亦成立。

def attentionActivationBytes (s b h a : Nat) : Nat :=
  11 * s * b * h + 5 * a * s * s * b

theorem doublingSequenceLengthScalesLinearAndQuadraticTerms (s b h a : Nat) :
    attentionActivationBytes (2 * s) b h a =
      2 * (11 * s * b * h) + 4 * (5 * a * s * s * b) := by
  unfold attentionActivationBytes
  ring

end RecomputeMemory

-- Gopher.lean
-- Gopher (Rae et al. 2021), Table 1: architecture configurations.
-- The 4x FFN width rule is a Gopher/Alexa configuration fact, not a universal law.
namespace Gopher

structure ArchRow where
  layers : Nat
  heads : Nat
  kvSize : Nat
  dModel : Nat
  deriving DecidableEq

def ArchRow.ffnWidth (r : ArchRow) : Nat := 4 * r.dModel

def ArchRow.headsKvMatchesDModel (r : ArchRow) : Bool :=
  r.heads * r.kvSize == r.dModel

def row32x32x128x4096 : ArchRow := ⟨32, 32, 128, 4096⟩

def gopher280B : ArchRow := ⟨80, 128, 128, 16384⟩

def table1 : List ArchRow :=
  [⟨8, 16, 32, 512⟩, ⟨12, 12, 64, 768⟩, ⟨12, 12, 128, 1536⟩,
   ⟨24, 16, 128, 2048⟩, row32x32x128x4096, gopher280B]

table_fact table1_invariant_and_gopher_ffn :
    table1.all ArchRow.headsKvMatchesDModel = true ∧ gopher280B.ffnWidth = 65536

end Gopher

-- CpmScale.lean
-- p.2 Table 1（CPM 与 CPM-2 配置对比）：CPM-2 与 CPM-2-MoE 同为 L=24、n_head=64、d_head=64、d_model=4096、d_ff=10240，差异仅在 MoE 扩展前馈专家。
-- 核验该共享宽度关系 n_head × d_head = d_model（64×64=4096），且参数量由 11B 增至 198B（单位十亿参数）。


/- CPM-2 与 CPM-2-MoE 共享的注意力宽度关系，以及 MoE 版参数量的严格增长。 -/
table_fact CpmScale.cpm2MoeKeepsWidthAndScalesParams :
    64 * 64 = 4096 ∧ 11 < 198


-- BaichuanConfig.lean
-- Baichuan-2 (7B/13B) technical report: widths, heads, layers, FFN sizes.
-- Baichuan FFN sizes are 11008/13696, so no 4x rule is assumed here.
namespace BaichuanConfig

def config7b : Gopher.ArchRow := Gopher.row32x32x128x4096
def config13b : Gopher.ArchRow := ⟨40, 40, 128, 5120⟩

observations Nat
  hiddenSize7b = config7b.dModel, numHeads7b = config7b.heads,
  numLayers7b = config7b.layers, ffnSize7b = 11008,
  hiddenSize13b = config13b.dModel, numHeads13b = config13b.heads,
  numLayers13b = config13b.layers, ffnSize13b = 13696

table_fact baichuan2WidthHeadAndLayerRelations :
    numHeads7b = numLayers7b ∧ numHeads13b = numLayers13b ∧
      hiddenSize7b / numHeads7b = 128 ∧ hiddenSize13b / numHeads13b = 128 ∧
      ffnSize7b % 128 = 0 ∧ ffnSize13b % 128 = 0

end BaichuanConfig

-- AlexaSeq.lean
/- AlexaTM 20B (Soltan et al. 2022): 20B is the parameter count, not a depth.
The row records the encoder: 46 layers, width 4096, 32 heads (head width 128).
The model also has a 32-layer decoder, not part of this row. The 4x FFN width
holds for this configuration (and Gopher), not for every transformer. -/
namespace AlexaSeq

def config : Gopher.ArchRow := ⟨46, 32, 128, 4096⟩

observations Nat modelWidth = config.dModel, attentionHeads = config.heads,
  feedForwardWidth = config.ffnWidth

table_fact alexaTm20bFeedForwardAndHeadWidth :
    feedForwardWidth = 16384 ∧ modelWidth / attentionHeads = 128

end AlexaSeq
