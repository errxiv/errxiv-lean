namespace AlpacaFarm

-- 物理页 P052（正文 p.9）Table 2：胜率均以 Davinci003 为对手，单位 %，整数单位取 0.1 个百分点。
-- 模拟评估列 PPO 46.8 高于 SFT 52k 39.2（差 76 = 7.6 个百分点），但人类评估列 PPO 55.1 对 ChatGPT* 52.9 只领先 22（2.2 个百分点）；
-- 同表中 SFT 52k 与 SFT 10k 的模拟胜率次序（39.2 > 36.7）与人类胜率次序（40.7 < 44.3）相反。
theorem ppoGapsAndSftRankingFlipBetweenSimulatedAndHuman :
    (468 : Int) - 392 = 76 ∧ (551 : Int) - 529 = 22 ∧
      ((392 : Int) - 367) * ((407 : Int) - 443) < 0 := by
  decide

end AlpacaFarm
