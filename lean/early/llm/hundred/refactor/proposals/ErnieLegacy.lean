import ErnieCorpus

/- Optional compatibility layer. Restores the historical public definitions from
the single data object (no re-entered numbers) and certifies that the original
statement is definitionally the compact one. The compact project never imports
this file; old call sites use a one-line shim `import ErnieLegacy`. -/
namespace ErnieCorpus

def webCorpusInHundredMillionTokens : Nat := corpus.web
def searchCorpusInHundredMillionTokens : Nat := corpus.search

-- Historical literals recovered by reduction.
example : webCorpusInHundredMillionTokens = 3147 := rfl
example : searchCorpusInHundredMillionTokens = 424 := rfl

-- Original proposition, proved directly by the compact theorem: kernel-defeq.
example : webCorpusInHundredMillionTokens + searchCorpusInHundredMillionTokens = 3571 :=
  webAndSearchCorpusTotal

end ErnieCorpus
