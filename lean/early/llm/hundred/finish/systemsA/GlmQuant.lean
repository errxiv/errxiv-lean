namespace GlmQuant

-- GLM-130B 论文印刷页 7 的表 2（左）：同一 GLM-130B、同一基准，MMLU acc（越高越好）FP16 44.75、INT4 44.80；LAMBADA acc FP16 80.21、INT4 79.47。
-- 以 0.01 个百分点为整数单位：MMLU 上 INT4 比 FP16 高 5 个单位（0.05 点），LAMBADA 上低 74 个单位（0.74 点），均为派生差值。

def mmluFp16InHundredthPoint : Nat := 4475

def mmluInt4InHundredthPoint : Nat := 4480

def lambadaFp16InHundredthPoint : Nat := 8021

def lambadaInt4InHundredthPoint : Nat := 7947

theorem int4VersusFp16AccuracyGaps :
    mmluInt4InHundredthPoint - mmluFp16InHundredthPoint = 5 ∧
      lambadaFp16InHundredthPoint - lambadaInt4InHundredthPoint = 74 := by
  decide

end GlmQuant
