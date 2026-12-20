namespace ErnieCorpus

-- ERNIE 3.0 论文印刷页 6 的表 1：Web 语料 314.7B tokens、Search 语料 42.4B tokens。
-- 统一取 0.1B = 1e8 tokens 为整数单位，故两者合计为 3571 个单位，即 357.1B tokens。

def webCorpusInHundredMillionTokens : Nat := 3147

def searchCorpusInHundredMillionTokens : Nat := 424

theorem webAndSearchCorpusTotal :
    webCorpusInHundredMillionTokens + searchCorpusInHundredMillionTokens = 3571 := by
  decide

end ErnieCorpus
