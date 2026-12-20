namespace VisualToolchain

-- P057 物理页5 表1：Image-to-Edge 与 Edge-to-Image 都在支持列表内，输出类型与下一步输入类型衔接，且两者是不同的 VFM 条目。
-- 图像/边缘图用 Nat 编号建模；常值实现给出反例：类型可组合不等于图像可逆，1 号图像往返后变成 0 号。
inductive Artifact
  | image
  | edge
  deriving DecidableEq

def imageToEdgeType : Artifact × Artifact := (Artifact.image, Artifact.edge)
def edgeToImageType : Artifact × Artifact := (Artifact.edge, Artifact.image)

def imageToEdgeConst : Nat → Nat := fun _ => 0
def edgeToImageConst : Nat → Nat := fun _ => 0

theorem image_edge_chain_composable_but_not_reversible :
    imageToEdgeType.2 = edgeToImageType.1
    ∧ imageToEdgeType.1 = edgeToImageType.2
    ∧ imageToEdgeType ≠ edgeToImageType
    ∧ edgeToImageConst (imageToEdgeConst 1) ≠ 1 := by
  decide

end VisualToolchain
