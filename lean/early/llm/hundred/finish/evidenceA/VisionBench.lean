namespace VisionBench

-- 物理页 P463（正文 p.6）Table 2：视觉感知全部用 accuracy（%），此处只用 MCI 组的 COCO 行，不与 OC 组同名 COCO 行混用。
-- 整数单位 0.01 个百分点：InstructBLIP 87.81 与 BLIP2 86.06 差 175（1.75 个百分点）；同表 ImgCls 的 ImageNet1K 上 mPLUG-Owl 26.68 与 LLaVA 23.50 差 318（3.18 个百分点）。
theorem instructBlipAndMplugOwlAccuracyGaps :
    (8781 : Int) - 8606 = 175 ∧ (2668 : Int) - 2350 = 318 := by
  decide

end VisionBench
