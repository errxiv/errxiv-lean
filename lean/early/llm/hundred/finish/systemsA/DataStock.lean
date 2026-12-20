namespace DataStock

-- “Will we run out of data?” 论文印刷页 2 的表 1：单位为 T = 1e12 tokens（cl100k_base 计），indexed web 中位数 510T、95% CI [130T, 2100T]；whole web 中位数 3100T、95% CI [1900T, 5200T]。
-- 保留区间含义：各自中位数落在自身 CI 内，且两个 CI 相互重叠，即 whole web 下界 1900T ≤ indexed web 上界 2100T。

def indexedWebMedianInTrillionTokens : Nat := 510

def indexedWebLowerInTrillionTokens : Nat := 130

def indexedWebUpperInTrillionTokens : Nat := 2100

def wholeWebMedianInTrillionTokens : Nat := 3100

def wholeWebLowerInTrillionTokens : Nat := 1900

def wholeWebUpperInTrillionTokens : Nat := 5200

theorem stockMediansInIntervalsAndIntervalsOverlap :
    indexedWebLowerInTrillionTokens ≤ indexedWebMedianInTrillionTokens ∧
      indexedWebMedianInTrillionTokens ≤ indexedWebUpperInTrillionTokens ∧
      wholeWebLowerInTrillionTokens ≤ wholeWebMedianInTrillionTokens ∧
      wholeWebMedianInTrillionTokens ≤ wholeWebUpperInTrillionTokens ∧
      wholeWebLowerInTrillionTokens ≤ indexedWebUpperInTrillionTokens := by
  decide

end DataStock
