-- p.9 Table 2（zero-shot image captioning，COCO Karpathy test 与 Flickr30k test）CIDEr 列：KOSMOS-1 (1.6B) 为 84.7 / 67.1，MetaLM 为 82.2 / 43.4。
-- 放大 10 倍记为 0.1 CIDEr；核验同数据集同指标下 KOSMOS-1 减 MetaLM 在 COCO 为 25（2.5）、Flickr30k 为 237（23.7），排除带示例的 Flamingo 行。
namespace PerceptionLanguage

/-- 真 zero-shot CIDEr 差（单位 0.1 CIDEr）：COCO 与 Flickr30k 上 KOSMOS-1 均高于 MetaLM。 -/
theorem kosmos1ExceedsMetaLMOnZeroShotCider :
    847 - 822 = 25 ∧ 671 - 434 = 237 := by
  decide

end PerceptionLanguage
