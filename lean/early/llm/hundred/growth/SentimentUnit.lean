import Mathlib.Tactic.NormNum

/- Source: "Generating Reviews and Discovering Sentiment" (P139), PDF p.4, Table 2 (IMDB
   sentiment classification, ERROR column): NB-SVM trigram 8.13%, sentiment unit 7.70%,
   byte mLSTM full representation 7.12%.  Values are integers in hundredths of a percent.
   Scope: the single-unit gain over NB-SVM and the small extra gain from using all units. -/

namespace SentimentUnit

/-- Reported IMDB error of NB-SVM trigram: 8.13%. -/
def nbSvmError : ℕ := 813

/-- Reported IMDB error of the single sentiment unit: 7.70%. -/
def sentimentUnitError : ℕ := 770

/-- Reported IMDB error of the full 4096-unit representation: 7.12%. -/
def fullRepresentationError : ℕ := 712

/-- The single unit reduces error by 43 hundredths versus NB-SVM trigram, and the full
    representation adds only 58 hundredths more. -/
theorem unit_versus_full_representation :
    nbSvmError - sentimentUnitError = 43
      ∧ sentimentUnitError - fullRepresentationError = 58 := by
  norm_num [nbSvmError, sentimentUnitError, fullRepresentationError]

end SentimentUnit
