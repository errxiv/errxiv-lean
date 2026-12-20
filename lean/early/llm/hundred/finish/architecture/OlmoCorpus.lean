-- p.3 Table 2（Dolma 组成，token 数以 GPT-NeoX 分词器统计，单位十亿 token）：Common Crawl 网页 2180、Total 2668。
-- 保留原文的近似精度与十亿 token 单位，核验网页源严格超过总量一半（2×2180 > 2668），其余源合计 488。
namespace OlmoCorpus

/-- Dolma 中 Common Crawl 网页 token 数（十亿）超过全库总量的一半。 -/
theorem commonCrawlTokensExceedHalfOfDolma :
    2 * 2180 > 2668 ∧ 2668 - 2180 = 488 := by
  decide

end OlmoCorpus
