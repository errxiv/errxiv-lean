-- p.2 Table 1（CPM 与 CPM-2 配置对比）：CPM-2 与 CPM-2-MoE 同为 L=24、n_head=64、d_head=64、d_model=4096、d_ff=10240，差异仅在 MoE 扩展前馈专家。
-- 核验该共享宽度关系 n_head × d_head = d_model（64×64=4096），且参数量由 11B 增至 198B（单位十亿参数）。
namespace CpmScale

/-- CPM-2 与 CPM-2-MoE 共享的注意力宽度关系，以及 MoE 版参数量的严格增长。 -/
theorem cpm2MoeKeepsWidthAndScalesParams :
    64 * 64 = 4096 ∧ 11 < 198 := by
  decide

end CpmScale
