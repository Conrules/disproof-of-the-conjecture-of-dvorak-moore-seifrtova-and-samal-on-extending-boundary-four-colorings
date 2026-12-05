import NearEuler.FanBoundary
import NearEuler.ForcedPath
import NearEuler.FanHue
import NearEuler.FanParity
import NearEuler.Separation

namespace NearEuler

/-- The geometric input in Proposition 4.1. The selected faces and
the separating walks are measured in the skeleton's inherited embedding. -/
structure StrengthenedGeometry (perimeter amount : ℕ) where
  V : Type
  W : Type
  E : Type
  F : Type
  K : Type
  [finiteV : Fintype V]
  [finiteW : Fintype W]
  [finiteE : Fintype E]
  [finiteF : Fintype F]
  H : SimpleGraph V
  G : SimpleGraph W
  boundary : Boundary G perimeter
  skeleton : SphericalPolygonMap H E F
  triangulation : PlaneFan (K := K) skeleton G boundary
  bipartite : H.IsBipartite
  chordless : triangulation.boundary.Chordless
  old_outer_neighbors : triangulation.boundary.AtMostTwoOuterNeighbors
  face_outer_neighbors : ∀ f : K,
    ({v | v ∈ triangulation.boundary.vertices ∧ skeleton.onFace (triangulation.bounded f).1 v} : Set V).ncard ≤ 2
  no_four_cycle : IsEmpty (Boundary H 4)
  selected : Fin amount ↪ K
  face_length_six : ∀ j,
    6 ≤ ({v | skeleton.onFace (triangulation.bounded (selected j)).1 v} : Set V).ncard
  face_separation : ∀ i j, i ≠ j →
    ∀ u, skeleton.onFace (triangulation.bounded (selected i)).1 u →
      ∀ v, skeleton.onFace (triangulation.bounded (selected j)).1 v →
        (amount : ENat) ≤ H.edist u v
  no_short_separation :
    ∀ {u} (w : H.Walk u u), w.length < perimeter →
      ∀ j, (skeleton.dualAway w.edges).Reachable
        (triangulation.bounded (selected j)).1 skeleton.exterior

attribute [local instance] StrengthenedGeometry.finiteV StrengthenedGeometry.finiteW
  StrengthenedGeometry.finiteE StrengthenedGeometry.finiteF

namespace StrengthenedGeometry

variable {perimeter amount : ℕ} (D : StrengthenedGeometry perimeter amount)

def removed : Set D.W := Set.range fun f : D.K => D.triangulation.labels (.inr f)

theorem removed_disjoint : Disjoint D.removed D.boundary.vertices := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨f,rfl⟩ on
  exact D.triangulation.center_off_boundary f on

theorem removed_independent : D.G.IsIndepSet D.removed := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
  exact D.triangulation.adjacent_centers a b

theorem even_interior : ∀ v ∉ D.boundary.vertices, Even (Nat.card {u // D.G.Adj v u}) :=
  D.triangulation.even_interior_of_bipartite D.bipartite

/-- Deleting exactly the face centers recovers the original skeleton. -/
noncomputable def deleteCenters : D.H ≃g D.G.induce D.removedᶜ := by
  let old (v : D.V) : {w : D.W // w ∈ D.removedᶜ} :=
    ⟨D.triangulation.labels (.inl v),fun ⟨f,h⟩ =>
      Sum.inr_ne_inl (D.triangulation.labels.injective h)⟩
  have bij : Function.Bijective old := by
    constructor
    · intro u v eq
      have same : D.triangulation.labels (.inl u) = D.triangulation.labels (.inl v) :=
        congrArg (fun w : {x : D.W // x ∈ D.removedᶜ} => w.val) eq
      exact Sum.inl.inj (D.triangulation.labels.injective same)
    · intro w
      obtain ⟨value,eq⟩ := D.triangulation.labels.surjective w.val
      rcases value with v|f
      · exact ⟨v,Subtype.ext eq⟩
      · exact (w.property ⟨f,eq⟩).elim
  exact ⟨Equiv.ofBijective old bij,fun {a b} => D.triangulation.adjacent_old a b⟩

end StrengthenedGeometry

structure StrengthenedRefutation (perimeter amount : ℕ) where
  geometry : StrengthenedGeometry perimeter amount
  chordless : geometry.boundary.Chordless
  outer_neighbors : geometry.boundary.AtMostTwoOuterNeighbors
  hue : geometry.G.Coloring Hue
  precoloring : Fin perimeter → Color
  viable : Viable geometry.boundary hue precoloring
  obstructed : ¬ Extends geometry.boundary precoloring

theorem strengthened_of_geometry {perimeter amount : ℕ} (D : StrengthenedGeometry perimeter amount)
    (large : 6 ≤ perimeter) (even : perimeter % 2 = 0)
    (h : D.G.Coloring Hue)
    (align : ∀ i : Fin perimeter, h (D.boundary.label i) = alternatingHue i.val)
    (p₁ p₂ : D.W) (center : D.K)
    (inner : D.G.Adj (D.boundary.label ⟨0,by omega⟩) p₁ ∧ D.G.Adj p₁ p₂ ∧
      D.G.Adj p₂ (D.boundary.label ⟨3,by omega⟩))
    (hues : h p₁ = 1 ∧ h p₂ = 0)
    (spokes : ∀ w ∈ ({D.boundary.label ⟨0,by omega⟩,p₁,p₂,D.boundary.label ⟨3,by omega⟩} : Set D.W),
      D.G.Adj (D.triangulation.labels (.inr center)) w) :
    Nonempty (StrengthenedRefutation perimeter amount) := by
  have result := D.triangulation.paired_path_obstruction h large even align p₁ p₂ center inner hues spokes
  exact ⟨⟨D,D.triangulation.chordless_iff.mpr D.chordless,
    D.triangulation.outer_neighbors_iff.mpr ⟨D.old_outer_neighbors,D.face_outer_neighbors⟩,
    h,Grid.chosenColors perimeter,result.1,result.2⟩⟩

/-- Recover the hue coloring from the bipartite skeleton. With the inner
path and the central face present, the remaining hypotheses are geometric. -/
theorem strengthened_of_bipartite_geometry {perimeter amount : ℕ}
    (D : StrengthenedGeometry perimeter amount)
    (large : 6 ≤ perimeter) (even : perimeter % 2 = 0)
    (u v : D.V) (center : D.K)
    (inner : D.G.Adj (D.boundary.label ⟨0,by omega⟩) (D.triangulation.labels (.inl u)) ∧
      D.G.Adj (D.triangulation.labels (.inl u)) (D.triangulation.labels (.inl v)) ∧
      D.G.Adj (D.triangulation.labels (.inl v)) (D.boundary.label ⟨3,by omega⟩))
    (spokes : ∀ w ∈ ({D.boundary.label ⟨0,by omega⟩,D.triangulation.labels (.inl u),
        D.triangulation.labels (.inl v),D.boundary.label ⟨3,by omega⟩} : Set D.W),
      D.G.Adj (D.triangulation.labels (.inr center)) w) :
    Nonempty (StrengthenedRefutation perimeter amount) := by
  obtain ⟨h,align,oldRange,_⟩ := D.triangulation.normalized_hue D.bipartite (by omega)
  have initial : h (D.boundary.label ⟨0,by omega⟩) = 0 := by
    simpa [alternatingHue] using align ⟨0,by omega⟩
  have first : h (D.triangulation.labels (.inl u)) = 1 :=
    (oldRange u).resolve_left (fun eq => h.valid inner.1 (initial.trans eq.symm))
  have second : h (D.triangulation.labels (.inl v)) = 0 :=
    (oldRange v).resolve_right (fun eq => h.valid inner.2.1 (first.trans eq.symm))
  exact strengthened_of_geometry D large even h align _ _ center inner ⟨first,second⟩ spokes


end NearEuler
