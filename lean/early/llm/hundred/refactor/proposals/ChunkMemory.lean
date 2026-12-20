import PaperTables

-- YARD / chunked memory (10B vs 18B): 块大小与利用率（万分比）。
namespace ChunkMemory

observations chunkSize10bYard = 288, chunkSize18bYard = 312,
  util10bYardInHundredthPercent = 9447, util18bYardInHundredthPercent = 9150

table_fact yardChunkSizeAndUtilizationComparison :
    chunkSize10bYard < chunkSize18bYard ∧
      util18bYardInHundredthPercent < util10bYardInHundredthPercent

end ChunkMemory
