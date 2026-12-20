namespace BanditPrompts

-- 物理页 P473（正文 p.6）Table 1：报告的是 3 个随机种子下最佳指令的平均测试准确率（括号内为标准误，此处只用均值）。
-- 以 0.0001 准确率为整数单位：antonyms 任务 INSTINCT 0.8467 对 InstructZero 0.8267 差 200（0.0200），对 APE 0.6367 差 2100（0.2100）。
theorem instinctMeanAccuracyGapsOnAntonyms :
    (8467 : Int) - 8267 = 200 ∧ (8467 : Int) - 6367 = 2100 := by
  decide

end BanditPrompts
