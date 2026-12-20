/- ERNIE 3.0 (Sun et al. 2021) pretraining corpus table.
Unit: 10^8 tokens (亿 tokens). Single data object; each number entered once. -/
namespace ErnieCorpus

structure Corpus where
  web : Nat
  search : Nat

-- Table row: web corpus 3147, search corpus 424 (unit: 10^8 tokens).
def corpus : Corpus := { web := 3147, search := 424 }

-- Reported total: web + search = 3571 (unit: 10^8 tokens).
theorem webAndSearchCorpusTotal : corpus.web + corpus.search = 3571 := by decide

end ErnieCorpus
