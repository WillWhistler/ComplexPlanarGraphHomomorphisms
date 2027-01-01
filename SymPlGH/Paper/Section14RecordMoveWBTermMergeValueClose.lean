module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDenotesFaces
public import SymPlGH.Paper.Section14RecordMoveShadedFacesClose

/-!
# The unshaded bigon on records: the value of the merged content on legs (Theorem 14.10)

The content of the merged face is the content beyond rotated by `U S`, beside the disk rotated by the near side of
the root crossing, closed at `S` against the near side of `P`, and rotated by `V`. Read on the legs `U A V` of the new
reading, it is the sum over the legs of `S` of the disk at `A` and `S` reversed times the content beyond at `U S V`
(`merge_close_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem map_assign_off (base : ℕ → ℕ) (ns l : List ℕ) (X : List ℕ) (h : ∀ n ∈ X, n ∉ ns) :
    X.map (assign base ns l) = X.map base :=
  List.map_congr_left fun n hn => assign_of_not_mem base ns l (h n hn)

theorem rotateOut_f_app (x : NVal) (n : ℕ) (p q : List ℕ) (hp : p.length = x.tgt.length - n) (i : List ℕ) :
    (NVal.rotateOut n x).f (p ++ q) i = x.f (q ++ p) i := by
  simp only [NVal.rotateOut]
  rw [List.drop_left' hp, List.take_left' hp]

theorem tensor_f_app (x y : NVal) (p q : List ℕ) (hp : p.length = x.tgt.length) :
    (x.tensor y).f (p ++ q) [] = x.f p [] * y.f q [] := by
  simp only [NVal.tensor]
  rw [List.take_left' hp, List.drop_left' hp]
  simp

/-- **The merged content on legs.** -/
theorem merge_close_value (dim : ℕ → ℕ) (ltr : ℕ → Letter) (vB vD : NVal) (U S V A : List ℕ)
    (hnd : (U ++ S ++ V ++ A).Nodup) (hB : vB.tgt.length = U.length + S.length + V.length)
    (hBd : ((vB.tgt.drop U.length).take S.length).map (fun a => dim a.1) = S.map fun n => dim (ltr n).1)
    (hD : vD.tgt.length = A.length + S.length) (ℓ : ℕ → ℕ) :
    (NVal.rotateOut V.length (NVal.closeOut dim (V.length + U.length) S.length
      ((NVal.rotateOut (U.length + S.length) vB).tensor (NVal.rotateOut A.length vD)))).f ((U ++ A ++ V).map ℓ) [] =
    sumVars (fun n => dim (ltr n).1) S (fun ℓ₁ => vD.f ((A ++ S.reverse).map ℓ₁) [] *
      vB.f ((U ++ S ++ V).map ℓ₁) []) ℓ := by
  have hS : S.Nodup := by
    have := hnd; simp only [List.nodup_append] at this; exact this.1.1.2.1
  have hU : ∀ n ∈ U, n ∉ S := fun n hn hs => by
    have := hnd; simp only [List.nodup_append, List.mem_append] at this
    exact this.1.1.2.2 n hn n hs rfl
  have hV : ∀ n ∈ V, n ∉ S := fun n hn hs => by
    have := hnd; simp only [List.nodup_append, List.mem_append] at this
    exact this.1.2.2 n (Or.inr hs) n hn rfl
  have hA : ∀ n ∈ A, n ∉ S := fun n hn hs => by
    have := hnd; simp only [List.nodup_append, List.mem_append] at this
    exact this.2.2 n (Or.inl (Or.inr hs)) n hn rfl
  rw [sumVars_eq_sumOver dim ltr]
  set rB := NVal.rotateOut (U.length + S.length) vB with hrB
  set rD := NVal.rotateOut A.length vD with hrD
  have hrBl : rB.tgt.length = U.length + S.length + V.length := by simp [hrB, NVal.rotateOut, hB]; omega
  have hrDl : rD.tgt.length = A.length + S.length := by simp [hrD, NVal.rotateOut, hD]; omega
  set T := rB.tensor rD with hT
  have hTl : T.tgt.length = U.length + S.length + V.length + (A.length + S.length) := by
    simp [hT, NVal.tensor, hrBl, hrDl]
  set X := NVal.closeOut dim (V.length + U.length) S.length T with hX
  have hXl : X.tgt.length = U.length + A.length + V.length := by
    simp [hX, NVal.closeOut, hTl] <;> omega
  rw [List.map_append, rotateOut_f_app X V.length (List.map ℓ (U ++ A)) (List.map ℓ V) (by simp [hXl])]
  rw [show List.map ℓ V ++ List.map ℓ (U ++ A) = (List.map ℓ V ++ List.map ℓ U) ++ List.map ℓ A by simp,
    hX, closeOut_f dim (V.length + U.length) S.length T (List.map ℓ V ++ List.map ℓ U) (List.map ℓ A) (by simp)]
  -- the letters of the closing are those of `S`
  have hlet : ((T.tgt.drop (V.length + U.length)).take S.length).map (fun a => dim a.1) =
      (S.map ltr).map (fun a => dim a.1) := by
    have e : (T.tgt.drop (V.length + U.length)).take S.length = (vB.tgt.drop U.length).take S.length := by
      set BU := vB.tgt.take U.length with hBU
      set BS := (vB.tgt.drop U.length).take S.length with hBS
      set BV := vB.tgt.drop (U.length + S.length) with hBV
      have hsplit : vB.tgt = BU ++ BS ++ BV := by
        rw [hBU, hBS, hBV, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      have lU : BU.length = U.length := by simp [hBU, hB] <;> omega
      have lS : BS.length = S.length := by simp [hBS, hB] <;> omega
      have lV : BV.length = V.length := by simp [hBV, hB] <;> omega
      have hrBt : rB.tgt = BV ++ (BU ++ BS) := by
        simp only [hrB, NVal.rotateOut]
        rw [hsplit, List.append_assoc, show U.length + S.length = (BU ++ BS).length by simp [lU, lS],
          ← List.append_assoc, List.drop_left, List.take_left]
      simp only [hT, NVal.tensor]
      rw [hrBt, show V.length + U.length = (BV ++ BU).length by simp [lU, lV],
        show BV ++ (BU ++ BS) ++ rD.tgt = (BV ++ BU) ++ (BS ++ rD.tgt) by simp, List.drop_left, List.take_left' lS]
    rw [e, hBd, List.map_map]
    rfl
  rw [sumOver_dims dim _ _ hlet]
  refine sumOver_congr' dim _ fun l hl => ?_
  have hll : l.length = S.length := by rw [valid_length hl, List.length_map]
  rw [show List.map ℓ V ++ List.map ℓ U ++ l ++ l.reverse ++ List.map ℓ A =
      (List.map ℓ V ++ List.map ℓ U ++ l) ++ (l.reverse ++ List.map ℓ A) by simp,
    hT, tensor_f_app rB rD _ _ (by simp [hrBl, hll]; omega), List.append_assoc (List.map ℓ V),
    hrB, rotateOut_f_app vB _ (List.map ℓ V) (List.map ℓ U ++ l) (by simp [hB]),
    hrD, rotateOut_f_app vD _ l.reverse (List.map ℓ A) (by simp [hD, hll])]
  simp only [List.map_append, List.map_reverse, map_assign _ S l hS hll, map_assign_off _ S l U hU,
    map_assign_off _ S l V hV, map_assign_off _ S l A hA]
  rw [mul_comm]

/-- **The merged content on legs, against a map of the disk**: when the old disk content agrees with the map `dsk`
on the near side of the root crossing and the legs of `S` reversed, at indices below the dimensions. -/
theorem merge_close_value_disk (dim : ℕ → ℕ) (ltr : ℕ → Letter) (vB vD vN : NVal) (U S V A : List ℕ)
    (dsk : List ℕ → ℂ) (hnd : (U ++ S ++ V ++ A).Nodup) (hB : vB.tgt.length = U.length + S.length + V.length)
    (hBd : ((vB.tgt.drop U.length).take S.length).map (fun a => dim a.1) = S.map fun n => dim (ltr n).1)
    (hD : vD.tgt.length = A.length + S.length)
    (hN : ∀ ℓ : ℕ → ℕ, vN.f ((U ++ A ++ V).map ℓ) [] =
      (NVal.rotateOut V.length (NVal.closeOut dim (V.length + U.length) S.length
        ((NVal.rotateOut (U.length + S.length) vB).tensor (NVal.rotateOut A.length vD)))).f ((U ++ A ++ V).map ℓ) [])
    (hdisk : ∀ ℓ₁ : ℕ → ℕ, (∀ n ∈ A ++ S, ℓ₁ n < dim (ltr n).1) →
      vD.f ((A ++ S.reverse).map ℓ₁) [] = dsk ((A ++ S.reverse).map ℓ₁))
    (ℓ : ℕ → ℕ) (hℓ : ∀ n ∈ A, ℓ n < dim (ltr n).1) :
    vN.f ((U ++ A ++ V).map ℓ) [] =
      sumVars (fun n => dim (ltr n).1) S (fun ℓ₁ => dsk ((A ++ S.reverse).map ℓ₁) * vB.f ((U ++ S ++ V).map ℓ₁) []) ℓ := by
  rw [hN, merge_close_value dim ltr vB vD U S V A hnd hB hBd hD ℓ]
  have hA : ∀ n ∈ A, n ∉ S := fun n hn hs => by
    have := hnd; simp only [List.nodup_append, List.mem_append] at this
    exact this.2.2 n (Or.inl (Or.inr hs)) n hn rfl
  refine sumVars_congr_on _ S _ _ ℓ fun ℓ₁ hv => ?_
  rw [hdisk ℓ₁ fun n hn => ?_]
  rcases List.mem_append.mp hn with hn | hn
  · rw [hv.2 n (hA n hn)]; exact hℓ n hn
  · exact hv.1 n hn

/-- **The merged content on legs when `P` is bare**: nothing is closed, and the content beyond rotated by `U` sits
beside the disk. -/
theorem merge_close_value_bare (dim : ℕ → ℕ) (vB vD : NVal) (U V A : List ℕ)
    (hB : vB.tgt.length = U.length + V.length) (hD : vD.tgt.length = A.length) (ℓ : ℕ → ℕ) :
    (NVal.rotateOut V.length (NVal.closeOut dim (V.length + U.length) 0
      ((NVal.rotateOut U.length vB).tensor (NVal.rotateOut 0 vD)))).f ((U ++ A ++ V).map ℓ) [] =
    vD.f (A.map ℓ) [] * vB.f ((U ++ V).map ℓ) [] := by
  set rB := NVal.rotateOut U.length vB with hrB
  set rD := NVal.rotateOut 0 vD with hrD
  have hrBl : rB.tgt.length = U.length + V.length := by simp [hrB, NVal.rotateOut, hB]; omega
  have hrDl : rD.tgt.length = A.length := by simp [hrD, NVal.rotateOut, hD]
  set T := rB.tensor rD with hT
  have hTl : T.tgt.length = U.length + V.length + A.length := by simp [hT, NVal.tensor, hrBl, hrDl] <;> omega
  set X := NVal.closeOut dim (V.length + U.length) 0 T with hX
  have hXl : X.tgt.length = U.length + A.length + V.length := by
    simp [hX, NVal.closeOut, hTl] <;> omega
  rw [List.map_append, rotateOut_f_app X V.length (List.map ℓ (U ++ A)) (List.map ℓ V) (by simp [hXl])]
  rw [show List.map ℓ V ++ List.map ℓ (U ++ A) = (List.map ℓ V ++ List.map ℓ U) ++ List.map ℓ A by simp,
    hX, closeOut_f dim (V.length + U.length) 0 T (List.map ℓ V ++ List.map ℓ U) (List.map ℓ A) (by simp)]
  simp only [List.take_zero, sumOver, List.append_nil, List.reverse_nil]
  rw [hT, tensor_f_app rB rD _ _ (by simp [hrBl]; omega), hrB,
    rotateOut_f_app vB _ (List.map ℓ V) (List.map ℓ U) (by simp [hB]), hrD]
  simp only [NVal.rotateOut, Nat.sub_zero, hD]
  rw [show A.length = (List.map ℓ A).length by simp, List.drop_length, List.take_length, List.nil_append,
    List.map_append, mul_comm]

end SymPlGH.Paper.Section14Record
