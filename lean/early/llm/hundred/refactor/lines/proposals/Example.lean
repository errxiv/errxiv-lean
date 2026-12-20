import MeasuredFact

namespace ErnieCorpus
measured_fact webAndSearchCorpusTotal (web, search) :=
  (3147, 424) verifies web + search = 3571
end ErnieCorpus

namespace ListCorpus
measured_fact threeListTotal (first, second, third) :=
  ([1, 2], [3], [4, 5, 6]) verifies
  first.length + second.length + third.length = 6
end ListCorpus

example : ErnieCorpus.measurements = (3147, 424) := rfl
example : ErnieCorpus.webAndSearchCorpusTotal := ErnieCorpus.webAndSearchCorpusTotal
example : ListCorpus.measurements = ([1, 2], [3], [4, 5, 6]) := rfl
example : ListCorpus.threeListTotal := ListCorpus.threeListTotal
