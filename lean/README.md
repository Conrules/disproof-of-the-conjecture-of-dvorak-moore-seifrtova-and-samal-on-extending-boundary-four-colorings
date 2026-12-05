# 近欧拉三角剖分猜想 4 的 Lean 形式化

**修订稿定理 1.1 已完成。** 对每个偶数外圈长 `ℓ ≥ 6`、任意正整数 `d`、任意 `M ≥ ℓ`，`NearEuler.theorem1_1` 构造近欧拉三角剖分、内部独立集及其删除后的二部骨架。骨架有 `d` 个长度至少六且两两距离至少 `d` 的有界面。长度至多 `M` 的简单圈与外圈有相同的顶点集和边集。定理同时给出不能延拓的可行边界四色着色。 [定理与构造](NearEuler/Counterexamples.lean)

`NearEuler.conjecture4_counterexample` 直接核验原猜想的两个分隔条件。骨架无四圈。在面偶图中删去任一长度小于 `ℓ` 的游走所经过的边，每个选定的有界面仍可到达外面。 [分隔条件](NearEuler/Separation.lean) [原猜想](https://arxiv.org/html/2312.13061v1)

形式化选用与修订稿同一着色障碍，几何构造改用沿长内部路径接长耳。Lean 逐项检查有限组合球面嵌入的面边关联、面边界连通、顶点链环连通及欧拉示性数，并核验每个有界面加中心后的扇形三角剖分。组合模型的几何解释使用闭曲面分类和圆盘内的锥形细分。 [组合嵌入的定义](NearEuler/Surface.lean) [扇形三角剖分](NearEuler/Fan.lean)

修订稿命题 5.1 也已通过核验。`NearEuler.SphericalPolygonMap.four_boundary_extends` 证明，在组合圆盘三角剖分中，四边界上的任意可行四色预染均可延拓。 [四边界定理](NearEuler/FourBoundarySurface.lean)

**修订稿加强版命题 4.1 已完成。** `NearEuler.strengthened_proposition4_1` 在组合球面多边形映射模型中处理每个偶数 `ℓ ≥ 6` 和每个正整数 `d`。外圈无弦，每个内部顶点至多有两个外圈邻点。二部骨架无四圈，`d` 个选定有界面的长度至少六且两两距离至少 `d`。删除任一长度小于 `ℓ` 的游走经过的边后，这些面仍能在面偶图中到达外面。最终三角剖分给出可行但不能延拓的边界四色预染。公理审计仅列出 `propext`、`Classical.choice` 和 `Quot.sound`。 [全参数定理](NearEuler/StrengthenedGeneral.lean)

全参数构造沿三边外弧的两个端点分割耳条的一张面，并在两侧面加入轮毂。把轮辐细分成长路，把分割边细分成三边内路。内路与外侧三边弧提供网格刚性所需的两条路径。长轮辐让短游走无法切断每个扇区内的面偶图通路。若游走封住全部 `ℓ−3` 条长外弧边，余下的长度不足以封住三边内路和三边外弧中的任一条完整路径。 [分割与细分](NearEuler/EarGridMap.lean) [面偶图论证](NearEuler/EarGridDual.lean) [网格提升](NearEuler/FanGridLift.lean)

在 `ℓ = 6`、`d = 1` 时，`NearEuler.StrengthenedSix.strengthened_six_one` 给出完全核验的加强版实例。骨架有 30 个顶点和 36 条边。Lean 核验其平面组合数据、内部顶点至多两个外邻点、无四圈，以及任何长度小于六的闭游走都无法隔开选定面。 [六边界实例](NearEuler/StrengthenedSix.lean)


## 构建与审计

在本目录使用 Lean 4.33.1 和锁定的 Mathlib 依赖。

~~~sh
lake exe cache get
lake build NearEuler
lake env lean NearEuler/Audit.lean
~~~
