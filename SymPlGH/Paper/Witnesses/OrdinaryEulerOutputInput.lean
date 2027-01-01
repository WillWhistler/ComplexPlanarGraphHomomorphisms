module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerOutput

/-!
# The sorted graph as a pinned plane input of the bipartite double

The prescribed face of the output is the face of the first dart of the sorted graph that follows
a spoke in the row of the first port (`Double.faceDart`). Every port has a corner on that face,
so pins at ports are cofacial (`Double.outInput`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

namespace Apex

variable {m k : ℕ}

/-- The first dart of `G` that follows a spoke in a cyclic row. -/
def nextKept (L : List (Dart (Fin (m + k)))) : Option (Dart (Fin (m + k))) :=
  (L.zip (L.rotate 1)).findSome? fun ab => if Kept ab.1 then none else if Kept ab.2 then some ab.2
      else none

theorem mem_zip_rotate {α : Type*} {L : List α} {a b : α} (h : (a, b) ∈ L.zip (L.rotate 1)) :
    ∃ i, ∃ hi : i < L.length, a = L[i] ∧ b = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  have hi' : i < L.length := by simp at hi; omega
  refine ⟨i, hi', ?_, ?_⟩
  · have := congrArg Prod.fst he
    simp only [List.getElem_zip] at this
    exact this.symm
  · have := congrArg Prod.snd he
    simp only [List.getElem_zip, List.getElem_rotate] at this
    exact this.symm

theorem nextKept_spec {L : List (Dart (Fin (m + k)))} (hL : L.Nodup) {b : Dart (Fin (m + k))}
    (h : nextKept L = some b) : ∃ a ∈ L, ¬ Kept a ∧ Kept b ∧ L.formPerm a = b := by
  obtain ⟨⟨a, b'⟩, hab, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only at hf
  split_ifs at hf with h1 h2
  cases hf
  obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_rotate hab
  exact ⟨_, List.getElem_mem hi, h1, h2, List.formPerm_apply_getElem L hL i hi⟩

theorem nextKept_isSome {L : List (Dart (Fin (m + k)))} (hL : L.Nodup) {a : Dart (Fin (m + k))}
    (ha : a ∈ L) (h1 : ¬ Kept a) (h2 : Kept (L.formPerm a)) : (nextKept L).isSome := by
  unfold nextKept
  rw [List.findSome?_isSome_iff]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  refine ⟨(L[i], L.formPerm L[i]), ?_, ?_⟩
  · rw [List.formPerm_apply_getElem L hL i hi, List.mem_iff_getElem]
    refine ⟨i, by simp; omega, ?_⟩
    simp only [List.getElem_zip, List.getElem_rotate]
  · simp [h1, h2]

end Apex

namespace Double

variable {Q : SymPlGH.TwoSorted.GraphCode} {p : ℕ} (h : Q.Valid)
    (P : Fin (p + 1) ↪ Fin Q.leftVertices)
  (hconn : ∀ u v, (codeGraph (code Q) (code_valid h)).componentSetoid Finset.univ u v)
  (hm : 0 < (code Q).edges.length)

/-- The vertex of the port `i` in the apex graph. -/
abbrev portVertex (i : Fin (p + 1)) : Fin (Q.leftVertices + Q.rightVertices + 1) :=
  (Fin.castAdd Q.rightVertices (P i)).castSucc

/-- The row of the first port in the rotation of the apex graph. -/
abbrev firstRow : List (Dart (Fin ((code Q).edges.length + (p + 1 + 1)))) :=
  (apexRows h P).row (portVertex P 0)

include hconn hm in
theorem port_spoke_then_kept (i : Fin (p + 1)) :
    ∃ s, ((apexGraph h P).dartPair s).1 = portVertex P i ∧ ¬ Apex.Kept s ∧
      Apex.Kept ((apexRows h P).rotation s) := by
  let _ : Nonempty (Fin (code Q).edges.length) := ⟨⟨0, hm⟩⟩
  obtain ⟨y, hy⟩ := Fisher.incident_of_connected hconn (Fin.castAdd Q.rightVertices (P i))
  exact Apex.exists_spoke_then_kept (hsrc h P) (hdst h P) (apexRows h P) (src_spoke h P i) hy

include hconn hm in
theorem firstRow_isSome : (Apex.nextKept (firstRow h P)).isSome := by
  obtain ⟨s, hs, h1, h2⟩ := port_spoke_then_kept h P hconn hm 0
  have hmem : s ∈ firstRow h P := ((apexRows h P).mem _ s).mpr hs
  refine Apex.nextKept_isSome ((apexRows h P).nodup _) hmem h1 ?_
  have := (apexRows h P).rotation_apply s
  rw [hs] at this
  rw [← this]
  exact h2

attribute [local irreducible] Apex.nextKept apexRows

/-- The dart after a spoke in the first row. -/
def firstNext : Dart (Fin ((code Q).edges.length + (p + 1 + 1))) :=
  (Apex.nextKept (firstRow h P)).get (firstRow_isSome h P hconn hm)

theorem firstNext_spec : ∃ a ∈ firstRow h P, ¬ Apex.Kept a ∧ Apex.Kept (firstNext h P hconn hm) ∧
    (firstRow h P).formPerm a = firstNext h P hconn hm := by
  have e : Apex.nextKept (m := (code Q).edges.length) (k := p + 1 + 1) (firstRow h P) =
      some (firstNext h P hconn hm) :=
    Option.eq_some_of_isSome (firstRow_isSome h P hconn hm)
  obtain ⟨a, ha, h1, h2, h3⟩ := Apex.nextKept_spec ((apexRows h P).nodup (portVertex P 0)) e
  exact ⟨a, ha, h1, h2, h3⟩

/-- **The prescribed face of the output**: the first dart of the sorted graph after a spoke at the
first port. -/
def faceDart : Dart (Fin (code Q).edges.length) :=
  Apex.lower (firstNext h P hconn hm) (firstNext_spec h P hconn hm).choose_spec.2.2.1

theorem faceDart_not_clean : ¬ Apex.Clean (apexRows h P) (Apex.lift (faceDart h P hconn hm)) := by
  obtain ⟨a, ha, h1, -, h3⟩ := firstNext_spec h P hconn hm
  unfold faceDart
  rw [Apex.lift_lower, ← h3]
  have hhost : ((apexGraph h P).dartPair a).1 = portVertex P 0 := ((apexRows h P).mem _ a).mp ha
  have := (apexRows h P).rotation_apply a
  rw [hhost] at this
  rw [← this]
  exact Apex.not_clean_rotation _ h1

theorem outRows_euler_central (D : SymPlGH.OrderedPortDrawing (toPlanarHomGraph (Q.toGraph h))
      (P.trans Function.Embedding.inl)) :
    (Q.leftVertices + Q.rightVertices) + Fintype.card (outRows h P).Face =
        (code Q).edges.length + 2 ∧
      ∀ x, ¬ Apex.Clean (apexRows h P) (Apex.lift x) →
        (outRows h P).faceOf x = (outRows h P).faceOf (faceDart h P hconn hm) :=
  Apex.euler_and_central (hsrc h P) (hdst h P) (apexRows h P) (spoke h P) hconn
    (apexRows_euler h P hconn D) _ (faceDart_not_clean h P hconn hm)

/-- Every port has a corner on the prescribed face. -/
theorem port_cofacial (D : SymPlGH.OrderedPortDrawing (toPlanarHomGraph (Q.toGraph h))
      (P.trans Function.Embedding.inl)) (i : Fin (p + 1)) :
    ∃ a, ((codeGraph (code Q) (code_valid h)).dartPair a).1 = Fin.castAdd Q.rightVertices (P i) ∧
      (outRows h P).faceOf a = (outRows h P).faceOf (faceDart h P hconn hm) := by
  let _ : Nonempty (Fin (code Q).edges.length) := ⟨⟨0, hm⟩⟩
  obtain ⟨y, hy⟩ := Fisher.incident_of_connected hconn (Fin.castAdd Q.rightVertices (P i))
  obtain ⟨x, hx, hc⟩ := Apex.exists_dart_next_to_spoke (hsrc h P) (hdst h P) (apexRows h P)
    (src_spoke h P i) hy
  exact ⟨x, hx, (outRows_euler_central h P hconn hm D).2 x hc⟩

/-- **The sorted graph with pins at the ports**, as a pinned plane input of the bipartite double:
the code of `Q`, the rotation without the apex, the face of `faceDart`, and the given pins. -/
def outInput {q' : ℕ} (D : SymPlGH.OrderedPortDrawing (toPlanarHomGraph (Q.toGraph h))
      (P.trans Function.Embedding.inl)) (pins : List
          (Fin (Q.leftVertices + Q.rightVertices) × Fin q'))
    (hpins : ∀ x ∈ pins, ∃ i, x.1 = Fin.castAdd Q.rightVertices (P i)) : PinnedFaceInput q' where
  graph := code Q
  valid := code_valid h
  rotation := outRows h P
  connected := hconn
  genusZero _ := (outRows_euler_central h P hconn hm D).1
  face := faceDart h P hconn hm
  pins := pins
  cofacial x hx _ := by
    obtain ⟨i, hi⟩ := hpins x hx
    obtain ⟨a, ha, hf⟩ := port_cofacial h P hconn hm D i
    exact ⟨a, ha.trans hi.symm, hf⟩

end Double

end SymPlGH.Paper.Witnesses
