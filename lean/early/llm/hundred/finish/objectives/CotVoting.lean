namespace CotVoting

-- 论文 p.7 §4.3.4 的 SC（Wang et al., 2023m）对多次采样答案做多数投票；图 7 为 3 次采样、2/3 一致。
-- 一般性质（纯计数，单位为“票数”）：若某答案票数严格超过其余各答案票数之和，则任一其他答案票数严格更少。
theorem strict_majority_beats_every_other_answer
    (correctVotes otherVotes restVotes : Nat)
    (hMajority : otherVotes + restVotes < correctVotes) :
    otherVotes < correctVotes := by
  omega

end CotVoting
