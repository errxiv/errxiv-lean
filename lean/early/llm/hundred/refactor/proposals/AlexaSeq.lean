import Gopher

/- AlexaTM 20B (Soltan et al. 2022): 20B is the parameter count, not a depth.
The row records the encoder: 46 layers, width 4096, 32 heads (head width 128).
The model also has a 32-layer decoder, not part of this row. The 4x FFN width
holds for this configuration (and Gopher), not for every transformer. -/
namespace AlexaSeq

def config : Gopher.ArchRow := ⟨46, 32, 128, 4096⟩

observations Nat modelWidth = config.dModel, attentionHeads = config.heads,
  feedForwardWidth = config.ffnWidth

theorem alexaTm20bFeedForwardAndHeadWidth :
    feedForwardWidth = 16384 ∧ modelWidth / attentionHeads = 128 := by
  decide

end AlexaSeq
