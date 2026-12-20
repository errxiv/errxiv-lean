import LegacyColumns

namespace DemoPaper

-- Compact data object: each number written once, right-nested product layout.
def measurements := (3147, 424, 3571)

legacy_columns [webCorpusInHundredMillionTokens, searchCorpusInHundredMillionTokens,
  webAndSearchCorpusTotal] from measurements

-- Restored columns reduce to the historical literals.
example : webCorpusInHundredMillionTokens = 3147 := rfl
example : searchCorpusInHundredMillionTokens = 424 := rfl
example : webAndSearchCorpusTotal = 3571 := rfl

end DemoPaper
