import Gopher

-- Baichuan-2 (7B/13B) technical report: widths, heads, layers, FFN sizes.
-- Baichuan FFN sizes are 11008/13696, so no 4x rule is assumed here.
namespace BaichuanConfig

def config7b : Gopher.ArchRow := ⟨32, 32, 128, 4096⟩
def config13b : Gopher.ArchRow := ⟨40, 40, 128, 5120⟩

observations Nat
  hiddenSize7b = config7b.dModel, numHeads7b = config7b.heads,
  numLayers7b = config7b.layers, ffnSize7b = 11008,
  hiddenSize13b = config13b.dModel, numHeads13b = config13b.heads,
  numLayers13b = config13b.layers, ffnSize13b = 13696

theorem baichuan2WidthHeadAndLayerRelations :
    numHeads7b = numLayers7b ∧ numHeads13b = numLayers13b ∧
      hiddenSize7b / numHeads7b = 128 ∧ hiddenSize13b / numHeads13b = 128 ∧
      ffnSize7b % 128 = 0 ∧ ffnSize13b % 128 = 0 := by
  decide

end BaichuanConfig
