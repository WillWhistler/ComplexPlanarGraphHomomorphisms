module

public import SymPlGH.Paper.Section14CompositeSnake

/-!
# The loop of a detached tree bent round (Section 14.10, Lemma 14.43, 'Trees')

In the tree of a map `φ_ψ` the disc of a subtree contains the part of the loop that passes the wires of the
subtree; its port meets the branch and the loop twice. Its term is the loop map `L : A A → A Ys` of the subtree (the
subtree from its branch beside the loop, then the loop passing its string) with the dual colour beside it and the
pairing of the colour (`bentV`). At the top the closing of the loop is bent round to meet it (`bentOne`): the
inclusion, the root leg and the bent closing, followed by the bent loop map of the root, is the map `φ_ψ`
(`top_bent_eqOn`), by the snake of the colour (`bentOne_cap_eqOn`). At the input `[u, b, c]` the bent loop map is the
loop map at the output `u` followed by its string (`bentV_f`). At an equality tensor the equality tensor with the cup
of the colour between its legs, followed by the bent loop maps of the two subtrees, is the bent loop map of the tree
(`eqBent_eqOn`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open scoped BigOperators

variable {d : ℕ → ℕ}

/-- **A loop map bent**: the dual colour beside the loop map `L : A A → A Ys`, then the pairing of the colour. -/
def bentV (d : ℕ → ℕ) (Av A : Letter) (L : NVal) (Ys : Word) : NVal :=
  NVal.comp d (NVal.tensor (NVal.idOn [Av]) L) (NVal.tensor (NVal.capOf [A]) (NVal.idOn Ys))

/-- The closing of the loop bent round: the dual colour beside the cup of the colour, then the closing beside it. -/
def bentOne (d : ℕ → ℕ) (Av A : Letter) (E2 : NVal) : NVal :=
  NVal.comp d (NVal.tensor (NVal.idOn [Av]) (NVal.cupOf [A])) (NVal.tensor E2 (NVal.idOn [Av]))

theorem swap_eqOn (f g : NVal) (U V U' V' : Word) (hf : f.src = U) (hg : g.src = V) (hf' : f.tgt = U')
    (hg' : g.tgt = V') :
    NVal.EqOn d (NVal.comp d (f.tensor (NVal.idOn V)) ((NVal.idOn U').tensor g))
      (NVal.comp d ((NVal.idOn U).tensor g) (f.tensor (NVal.idOn V'))) := by
  subst hf' hg'
  refine (NVal.interchange_eqOn f (NVal.idOn V) (NVal.idOn f.tgt) g rfl (by simp [NVal.idOn, hg])).trans ?_
  refine (NVal.EqOn.tensor (comp_idOn_right f) (comp_idOn_left' g hg)).trans ?_
  refine ((NVal.EqOn.tensor (comp_idOn_left' f hf) (comp_idOn_right g)).symm).trans ?_
  exact (NVal.interchange_eqOn (NVal.idOn U) g f (NVal.idOn g.tgt) (by simp [NVal.idOn, hf]) rfl).symm

theorem bentOne_src (Av A : Letter) (E2 : NVal) (h : E2.src = [Av, A]) : (bentOne d Av A E2).src = [Av] := by
  simp [bentOne, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf]

theorem bentOne_tgt (Av A : Letter) (E2 : NVal) (h : E2.tgt = []) : (bentOne d Av A E2).tgt = [Av] := by
  simp [bentOne, NVal.comp, NVal.tensor, NVal.idOn, h]

/-- **The closing bent round, then the pairing of the colour, is the closing.** -/
theorem bentOne_cap_eqOn (Av A : Letter) (hAd : WordNode.dualWord [A] = [Av]) (E2 : NVal) (hs : E2.src = [Av, A])
    (ht : E2.tgt = []) :
    NVal.EqOn d (NVal.comp d ((bentOne d Av A E2).tensor (NVal.idOn [A])) (NVal.capOf [A])) E2 := by
  have hcs : (NVal.capOf [A]).src = [Av, A] := by simp [NVal.capOf, hAd]
  have hcupt : (NVal.cupOf [A]).tgt = [A, Av] := by simp [NVal.cupOf, hAd]
  -- split the bent closing
  refine (NVal.EqOn.comp (tensor_comp_idOn_eqOn _ _ [A] (by simp [NVal.tensor, NVal.idOn, hcupt, hs]))
    (NVal.EqOn.refl _) (by simp [NVal.comp, NVal.tensor, NVal.idOn, ht, hcs])).trans ?_
  refine (NVal.comp_assoc_eqOn _ _ _ (by simp [NVal.tensor, NVal.idOn, hcupt, hs])
    (by simp [NVal.tensor, NVal.idOn, ht, hcs])).trans ?_
  -- the closing commutes with the pairing
  have e1 : NVal.EqOn d (NVal.comp d ((E2.tensor (NVal.idOn [Av])).tensor (NVal.idOn [A])) (NVal.capOf [A]))
      (NVal.comp d ((NVal.idOn [Av, A]).tensor (NVal.capOf [A])) E2) := by
    rw [NVal.tensor_assoc_eq]
    refine (NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl E2) (tensor_idOn_eqOn [Av] [A]))
      (NVal.unit_tensor_eqOn (NVal.capOf [A])).symm (by simp [NVal.tensor, NVal.idOn, ht, hcs, hAd])).trans ?_
    show NVal.EqOn d (NVal.comp d (E2.tensor (NVal.idOn [Av, A])) ((NVal.idOn []).tensor (NVal.capOf [A]))) _
    refine (swap_eqOn E2 (NVal.capOf [A]) [Av, A] [Av, A] [] [] hs hcs ht rfl).trans ?_
    exact NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.tensor_unit_eqOn E2) (by simp [NVal.tensor, NVal.idOn, NVal.capOf, hs])
  refine (NVal.EqOn.comp (NVal.EqOn.refl _) e1 (by simp [NVal.tensor, NVal.idOn, NVal.comp, hcupt, hs])).trans ?_
  refine (NVal.comp_assoc_eqOn _ _ _ (by simp [NVal.tensor, NVal.idOn, hcupt, hcs]) (by simp [NVal.tensor, NVal.idOn, NVal.capOf, hs])).symm.trans ?_
  -- the snake of the colour
  have e2 : NVal.EqOn d (NVal.comp d (((NVal.idOn [Av]).tensor (NVal.cupOf [A])).tensor (NVal.idOn [A]))
      ((NVal.idOn [Av, A]).tensor (NVal.capOf [A]))) (NVal.idOn [Av, A]) := by
    rw [NVal.tensor_assoc_eq]
    refine (NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.tensor (tensor_idOn_eqOn [Av] [A]).symm (NVal.EqOn.refl _))
      (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hAd, hcs])).trans ?_
    rw [NVal.tensor_assoc_eq]
    refine (NVal.interchange_eqOn _ _ _ _ rfl (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.capOf, hAd])).trans ?_
    refine (NVal.EqOn.tensor (comp_idOn_right _) (snake_eqOn [A])).trans ?_
    exact tensor_idOn_eqOn [Av] [A]
  refine (NVal.EqOn.comp e2 (NVal.EqOn.refl E2) (by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf, hs])).trans ?_
  exact comp_idOn_left' E2 hs

/-- **The closing of the loop bent round at the top**: the inclusion, the root leg beside it and the closing bent
round, followed by the bent loop map, is the inclusion, the root leg and the loop map, and the closing. -/
theorem top_bent_eqOn (Av A : Letter) (hAd : WordNode.dualWord [A] = [Av]) (I E1 E2 L : NVal) (U Ys : Word)
    (hIs : I.src = U) (hIt : I.tgt = [Av, A]) (hE1s : E1.src = []) (hE1t : E1.tgt = [A]) (hE2s : E2.src = [Av, A])
    (hE2t : E2.tgt = []) (hLs : L.src = [A, A]) (hLt : L.tgt = A :: Ys) :
    NVal.EqOn d
      (NVal.comp d (NVal.comp d I (NVal.comp d ((NVal.idOn [Av]).tensor (E1.tensor (NVal.idOn [A])))
        ((bentOne d Av A E2).tensor (NVal.idOn [A, A])))) (bentV d Av A L Ys))
      (NVal.comp d I (NVal.comp d ((NVal.idOn [Av]).tensor (NVal.comp d (E1.tensor (NVal.idOn [A])) L))
        (E2.tensor (NVal.idOn Ys)))) := by
  have hcs : (NVal.capOf [A]).src = [Av, A] := by simp [NVal.capOf, hAd]
  have hbs := bentOne_src (d := d) Av A E2 hE2s
  have hbt := bentOne_tgt (d := d) Av A E2 hE2t
  set T1 := (NVal.idOn [Av]).tensor (E1.tensor (NVal.idOn [A])) with hT1
  set T2 := (bentOne d Av A E2).tensor (NVal.idOn [A, A]) with hT2
  set B1 := (NVal.idOn [Av]).tensor L with hB1
  set C := (NVal.capOf [A]).tensor (NVal.idOn Ys) with hC
  have hT1t : T1.tgt = [Av, A, A] := by simp [T1, NVal.tensor, NVal.idOn, hE1t]
  have hT2s : T2.src = [Av, A, A] := by simp [T2, NVal.tensor, NVal.idOn, hbs]
  have hT2t : T2.tgt = [Av, A, A] := by simp [T2, NVal.tensor, NVal.idOn, hbt]
  have hB1s : B1.src = [Av, A, A] := by simp [B1, NVal.tensor, NVal.idOn, hLs]
  have hB1t : B1.tgt = Av :: A :: Ys := by simp [B1, NVal.tensor, NVal.idOn, hLt]
  have hCs : C.src = Av :: A :: Ys := by simp [C, NVal.tensor, NVal.idOn, hcs]
  -- the bent closing passes the loop map, then meets the pairing
  have e1 : NVal.EqOn d (NVal.comp d T2 B1) (NVal.comp d B1 ((bentOne d Av A E2).tensor (NVal.idOn (A :: Ys)))) := by
    have := swap_eqOn (d := d) (bentOne d Av A E2) L [Av] [A, A] [Av] (A :: Ys) hbs hLs hbt hLt
    exact this
  have e2 : NVal.EqOn d (NVal.comp d ((bentOne d Av A E2).tensor (NVal.idOn (A :: Ys))) C) (E2.tensor (NVal.idOn Ys)) := by
    have h1 : (bentOne d Av A E2).tensor (NVal.idOn (A :: Ys)) =
        (bentOne d Av A E2).tensor (NVal.idOn ([A] ++ Ys)) := rfl
    rw [h1]
    refine (NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl _) (tensor_idOn_eqOn [A] Ys).symm) (NVal.EqOn.refl C)
      (by simp [NVal.tensor, NVal.idOn, hbt, hCs])).trans ?_
    rw [← NVal.tensor_assoc_eq]
    refine (NVal.interchange_eqOn _ _ _ _ (by simp [NVal.tensor, NVal.idOn, hbt, hcs]) rfl).trans ?_
    exact NVal.EqOn.tensor (bentOne_cap_eqOn Av A hAd E2 hE2s hE2t) (comp_idOn_left (NVal.idOn Ys))
  have eL : NVal.EqOn d (NVal.comp d (NVal.comp d I (NVal.comp d T1 T2)) (NVal.comp d B1 C))
      (NVal.comp d I (NVal.comp d T1 (NVal.comp d B1 (E2.tensor (NVal.idOn Ys))))) := by
    refine (NVal.comp_assoc_eqOn _ _ _ (by simp [hIt, NVal.comp, T1, NVal.tensor, NVal.idOn, hE1s])
      (by simp [NVal.comp, hT2t, hB1s])).trans ?_
    refine NVal.EqOn.comp (NVal.EqOn.refl I) ?_ (by simp [NVal.comp, hIt, T1, NVal.tensor, NVal.idOn, hE1s])
    refine (NVal.comp_assoc_eqOn _ _ _ (by rw [hT1t, hT2s]) (by simp [NVal.comp, hT2t, hB1s])).trans ?_
    refine NVal.EqOn.comp (NVal.EqOn.refl T1) ?_ (by simp [NVal.comp, hT1t, hT2s])
    refine (NVal.comp_assoc_eqOn _ _ _ (by rw [hT2t, hB1s]) (by rw [hB1t, hCs])).symm.trans ?_
    refine (NVal.EqOn.comp e1 (NVal.EqOn.refl C) (by simp [NVal.comp, NVal.tensor, NVal.idOn, hB1t, hCs])).trans ?_
    refine (NVal.comp_assoc_eqOn _ _ _ (by simp [hB1t, NVal.tensor, NVal.idOn, hbs])
      (by simp [NVal.tensor, NVal.idOn, hbt, hCs])).trans ?_
    exact NVal.EqOn.comp (NVal.EqOn.refl B1) e2 (by
      show B1.tgt = ((bentOne d Av A E2).tensor (NVal.idOn (A :: Ys))).src
      rw [hB1t]; simp only [NVal.tensor, NVal.idOn, hbs]; rfl)
  refine eL.trans ?_
  refine NVal.EqOn.comp (NVal.EqOn.refl I) ?_ (by simp [NVal.comp, hIt, T1, NVal.tensor, NVal.idOn, hE1s])
  refine NVal.EqOn.symm ?_
  refine (NVal.EqOn.comp (idOn_tensor_comp_eqOn [Av] _ L (by simp [NVal.tensor, NVal.idOn, hE1t, hLs]))
    (NVal.EqOn.refl _) (by simp [NVal.comp, NVal.tensor, NVal.idOn, hLt, hE2s])).trans ?_
  exact NVal.comp_assoc_eqOn _ _ _ (by simp [NVal.tensor, NVal.idOn, hE1t, hLs]) (by simp [NVal.tensor, NVal.idOn, hLt, hE2s])

/-- **The entries of a bent loop map**: at the output `y` and the input `[u, b, c]` (the dual colour, the branch, the
loop), the entry of the loop map at the output `u :: y` and the input `[b, c]`. -/
theorem bentV_f (Av A : Letter) (hAd : WordNode.dualWord [A] = [Av]) (L : NVal) (Ys : Word) (hLs : L.src = [A, A])
    (hLt : L.tgt = A :: Ys) {y : List ℕ} {u b c : ℕ} (vy : Valid d Ys y) (hu : u < d A.1) :
    (bentV d Av A L Ys).f y [u, b, c] = L.f (u :: y) [b, c] := by
  obtain ⟨ls, lt, lf⟩ := L
  dsimp only at hLs hLt
  subst hLs hLt
  have hAv : Av = (A.1, !A.2) := by
    have : WordNode.dualWord [A] = [(A.1, !A.2)] := rfl
    rw [this] at hAd; exact (List.singleton_inj.mp hAd).symm
  have hd : d Av.1 = d A.1 := by rw [hAv]
  have ly := valid_length vy
  unfold bentV
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, NVal.capOf, hAd])]
  show sumOver d ([Av] ++ (A :: Ys)) _ = _
  rw [sumOver_app, sumOver_single]
  simp only [sumOver_cons_letter]
  have step : ∀ (i : Fin (d Av.1)) (j : Fin (d A.1)) (l : List ℕ), Valid d Ys l →
      ((NVal.capOf [A]).tensor (NVal.idOn Ys)).f y ([(i : ℕ)] ++ (j : ℕ) :: l) *
        ((NVal.idOn [Av]).tensor { src := [A, A], tgt := A :: Ys, f := lf }).f ([(i : ℕ)] ++ (j : ℕ) :: l) [u, b, c] =
      (if (i : ℕ) = u then 1 else 0) * ((if (j : ℕ) = i then 1 else 0) *
        ((if y = l then 1 else 0) * lf ((j : ℕ) :: l) [b, c])) := by
    intro i j l vl
    simp only [NVal.tensor_f, NVal.capOf, NVal.idOn, List.length_append, List.length_cons, List.length_nil,
      List.length_singleton, hAd]
    simp only [List.take_zero, List.drop_zero, List.singleton_append]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.reverse_singleton,
      List.cons.injEq, and_true, true_and]
    by_cases h1 : (i : ℕ) = u <;> by_cases h2 : (j : ℕ) = i <;> by_cases h3 : y = l <;> simp [h1, h2, h3, eq_comm]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sumOver_congr d Ys fun l vl => step i j l vl]
  simp only [sumOver_mul_left, sumOver_delta_l d Ys y vy]
  rw [Finset.sum_eq_single ⟨u, hd ▸ hu⟩ (fun i _ hi => by
    have : (i : ℕ) ≠ u := fun e => hi (Fin.ext e)
    simp [this]) (by simp)]
  simp only [if_true]
  rw [Finset.sum_eq_single ⟨u, hu⟩ (fun j _ hj => by
    have : (j : ℕ) ≠ u := fun e => hj (Fin.ext e)
    simp [this]) (by simp)]
  simp

/-- The local tensor of an equality tensor of the tree in its port: the equality tensor with the cup of the colour
between its two further legs, `A → A A A^∨ A`. -/
def dupCupV (d : ℕ → ℕ) (A : Letter) (dup : NVal) : NVal :=
  NVal.comp d dup ((NVal.idOn [A]).tensor ((NVal.cupOf [A]).tensor (NVal.idOn [A])))

theorem dupCupV_f (A : Letter) (dup : NVal) (hs : dup.src = [A]) (ht : dup.tgt = [A, A]) {b p q r s : ℕ}
    (hp : p < d A.1) (hs' : s < d A.1) :
    (dupCupV d A dup).f [p, q, r, s] [b] = (if r = q then 1 else 0) * dup.f [p, s] [b] := by
  obtain ⟨ds, dt, df⟩ := dup
  dsimp only at hs ht
  subst hs ht
  unfold dupCupV
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, NVal.cupOf])]
  show sumOver d [A, A] _ = _
  simp only [sumOver, NVal.tensor_f, NVal.idOn, NVal.cupOf]
  have h1 : (WordNode.dualWord [A]).length = 1 := rfl
  simp only [List.length_singleton, List.length_nil, List.length_append, h1, List.take, List.drop,
    List.take_zero, List.drop_zero, List.reverse_singleton]
  simp only [List.cons.injEq, and_true, true_and]
  rw [Finset.sum_eq_single ⟨p, hp⟩ (fun i _ hi => by
    have : (i : ℕ) ≠ p := fun e => hi (Fin.ext e)
    simp [Ne.symm this]) (by simp)]
  rw [Finset.sum_eq_single ⟨s, hs'⟩ (fun i _ hi => by
    have : (i : ℕ) ≠ s := fun e => hi (Fin.ext e)
    simp [Ne.symm this]) (by simp)]
  by_cases h : r = q <;> simp [h]

/-- The inner composite of the loop at an equality tensor: the right subtree's loop map beside the branch, then the
left subtree's loop map. -/
theorem eqLoopInner_f (A : Letter) (Lr Lt : NVal) (Ysr Yst : Word) (hLrs : Lr.src = [A, A]) (hLrt : Lr.tgt = A :: Ysr)
    (hLts : Lt.src = [A, A]) (hLtt : Lt.tgt = A :: Yst) {yr yt : List ℕ} {u e1 e2 e3 : ℕ}
    (vyr : Valid d Ysr yr) (vyt : Valid d Yst yt) (he1 : e1 < d A.1) :
    (NVal.comp d ((NVal.idOn [A]).tensor Lt) (Lr.tensor (NVal.idOn Yst))).f (u :: (yr ++ yt)) [e1, e2, e3] =
      ∑ q : Fin (d A.1), Lr.f (u :: yr) [e1, q] * Lt.f ((q : ℕ) :: yt) [e2, e3] := by
  obtain ⟨rs, rt, rf⟩ := Lr
  obtain ⟨ts, tt, tf⟩ := Lt
  dsimp only at hLrs hLrt hLts hLtt
  subst hLrs hLrt hLts hLtt
  have lyr := valid_length vyr
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn])]
  show sumOver d ([A] ++ (A :: Yst)) _ = _
  rw [sumOver_app]
  simp only [sumOver_one_letter, sumOver]
  have step : ∀ (i x : Fin (d A.1)) (l : List ℕ), Valid d Yst l →
      ((⟨[A, A], A :: Ysr, rf⟩ : NVal).tensor (NVal.idOn Yst)).f (u :: (yr ++ yt)) ([(i : ℕ)] ++ (x : ℕ) :: l) *
        ((NVal.idOn [A]).tensor (⟨[A, A], A :: Yst, tf⟩ : NVal)).f ([(i : ℕ)] ++ (x : ℕ) :: l) [e1, e2, e3] =
      (if (i : ℕ) = e1 then 1 else 0) * ((if yt = l then 1 else 0) * (rf (u :: yr) [i, x] * tf ((x : ℕ) :: l) [e2, e3])) := by
    intro i x l vl
    have et : List.take (Ysr.length + 1) (u :: (yr ++ yt)) = u :: yr := by
      rw [show u :: (yr ++ yt) = (u :: yr) ++ yt from rfl]; exact List.take_left' (by simp [lyr])
    have ed : List.drop (Ysr.length + 1) (u :: (yr ++ yt)) = yt := by
      rw [show u :: (yr ++ yt) = (u :: yr) ++ yt from rfl]; exact List.drop_left' (by simp [lyr])
    simp only [NVal.tensor_f, NVal.idOn, List.length_cons, List.length_singleton, List.singleton_append,
      List.length_nil]
    simp only [et, ed]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true]
    by_cases h1 : (i : ℕ) = e1 <;> by_cases h2 : yt = l <;> simp [h1, h2] <;> ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => sumOver_congr d Yst fun l vl => step i x l vl]
  simp only [sumOver_mul_left, sumOver_delta_l d Yst yt vyt, ← Finset.mul_sum]
  rw [Finset.sum_eq_single ⟨e1, he1⟩ (fun i _ hi => by
    have : (i : ℕ) ≠ e1 := fun e => hi (Fin.ext e)
    simp [this]) (by simp)]
  simp

/-- **The loop map at an equality tensor**, at the output `u :: (yr ++ yt)` and the input `[b, c]`. -/
theorem eqLoop_f (A : Letter) (dup Lr Lt : NVal) (Ysr Yst : Word) (hds : dup.src = [A]) (hdt : dup.tgt = [A, A])
    (hLrs : Lr.src = [A, A]) (hLrt : Lr.tgt = A :: Ysr) (hLts : Lt.src = [A, A]) (hLtt : Lt.tgt = A :: Yst)
    {yr yt : List ℕ} {u b c : ℕ} (vyr : Valid d Ysr yr) (vyt : Valid d Yst yt) (hc : c < d A.1) :
    (NVal.comp d (dup.tensor (NVal.idOn [A])) (NVal.comp d ((NVal.idOn [A]).tensor Lt) (Lr.tensor (NVal.idOn Yst)))).f
        (u :: (yr ++ yt)) [b, c] =
      ∑ p : Fin (d A.1), ∑ s : Fin (d A.1), ∑ q : Fin (d A.1),
        Lr.f (u :: yr) [p, q] * Lt.f ((q : ℕ) :: yt) [s, c] * dup.f [p, s] [b] := by
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, NVal.comp, hdt, hLts])]
  show sumOver d (dup.tgt ++ [A]) _ = _
  rw [hdt]
  show sumOver d [A, A, A] _ = _
  simp only [sumOver]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_eq_single ⟨c, hc⟩ (fun e _ he => by
    have : (e : ℕ) ≠ c := fun h => he (Fin.ext h)
    simp [NVal.tensor_f, NVal.idOn, hdt, hds, this]) (by simp)]
  rw [eqLoopInner_f A Lr Lt Ysr Yst hLrs hLrt hLts hLtt vyr vyt p.isLt]
  simp only [NVal.tensor_f, NVal.idOn, hdt, hds, List.length_cons, List.length_nil]
  simp [Finset.sum_mul]

/-- **The construction (C1) at an equality tensor**, at the output `yr ++ yt` and the input `[u, b, c]`. -/
theorem eqDisc_f (A : Letter) (dup Lr Lt : NVal) (Ysr Yst : Word) (hds : dup.src = [A]) (hdt : dup.tgt = [A, A])
    (hLrs : Lr.src = [A, A]) (hLrt : Lr.tgt = A :: Ysr) (hLts : Lt.src = [A, A]) (hLtt : Lt.tgt = A :: Yst)
    {yr yt : List ℕ} {u b c : ℕ} (vyr : Valid d Ysr yr) (vyt : Valid d Yst yt) (hu : u < d A.1) (hc : c < d A.1) :
    (NVal.comp d ((NVal.idOn [(A.1, !A.2)]).tensor ((dupCupV d A dup).tensor (NVal.idOn [A])))
        ((bentV d (A.1, !A.2) A Lr Ysr).tensor (bentV d (A.1, !A.2) A Lt Yst))).f (yr ++ yt) [u, b, c] =
      ∑ p : Fin (d A.1), ∑ s : Fin (d A.1), ∑ q : Fin (d A.1),
        Lr.f (u :: yr) [p, q] * Lt.f ((q : ℕ) :: yt) [s, c] * dup.f [p, s] [b] := by
  have hAd : WordNode.dualWord [A] = [(A.1, !A.2)] := rfl
  have lyr := valid_length vyr
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, dupCupV, NVal.comp, NVal.cupOf, bentV, hLrs, hLts, hAd])]
  show sumOver d [(A.1, !A.2), A, A, (A.1, !A.2), A, A] _ = _
  simp only [sumOver]
  have ent : ∀ m0 m1 m2 m3 m4 m5 : ℕ, m0 < d A.1 → m1 < d A.1 → m3 < d A.1 → m4 < d A.1 →
      ((bentV d (A.1, !A.2) A Lr Ysr).tensor (bentV d (A.1, !A.2) A Lt Yst)).f (yr ++ yt) [m0, m1, m2, m3, m4, m5] *
        ((NVal.idOn [(A.1, !A.2)]).tensor ((dupCupV d A dup).tensor (NVal.idOn [A]))).f [m0, m1, m2, m3, m4, m5] [u, b, c] =
      (if m0 = u then 1 else 0) * ((if m3 = m2 then 1 else 0) * ((if m5 = c then 1 else 0) *
        (Lr.f (m0 :: yr) [m1, m2] * Lt.f (m3 :: yt) [m4, m5] * dup.f [m1, m4] [b]))) := by
    intro m0 m1 m2 m3 m4 m5 h0 h1 h3 h4
    have bs : (bentV d (A.1, !A.2) A Lr Ysr).src = [(A.1, !A.2), A, A] := by
      simp [bentV, NVal.comp, NVal.tensor, NVal.idOn, hLrs]
    have bt : (bentV d (A.1, !A.2) A Lr Ysr).tgt = Ysr := by
      simp [bentV, NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf]
    rw [NVal.tensor_f, bs, bt]
    rw [List.take_left' lyr, List.drop_left' lyr]
    simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero]
    rw [bentV_f (A.1, !A.2) A hAd Lr Ysr hLrs hLrt vyr h0, bentV_f (A.1, !A.2) A hAd Lt Yst hLts hLtt vyt h3]
    rw [NVal.tensor_f]
    simp only [NVal.idOn, NVal.tensor_f, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero]
    have dcs : (dupCupV d A dup).src = [A] := by simp [dupCupV, NVal.comp, hds]
    have dct : (dupCupV d A dup).tgt = [A, A, (A.1, !A.2), A] := by
      simp [dupCupV, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, hAd]
    simp only [dcs, dct, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero]
    rw [dupCupV_f A dup hds hdt h1 h4]
    by_cases e0 : m0 = u <;> by_cases e3 : m3 = m2 <;> by_cases e5 : m5 = c <;> simp_all <;> ring
  rw [Finset.sum_congr rfl fun (m0 : Fin (d A.1)) _ => Finset.sum_congr rfl fun (m1 : Fin (d A.1)) _ =>
    Finset.sum_congr rfl fun (m2 : Fin (d A.1)) _ => Finset.sum_congr rfl fun (m3 : Fin (d A.1)) _ =>
      Finset.sum_congr rfl fun (m4 : Fin (d A.1)) _ => Finset.sum_congr rfl fun (m5 : Fin (d A.1)) _ =>
        ent m0 m1 m2 m3 m4 m5 m0.isLt m1.isLt m3.isLt m4.isLt]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single ⟨u, hu⟩ (fun i _ hi => by
    have : (i : ℕ) ≠ u := fun e => hi (Fin.ext e)
    simp [this]) (by simp)]
  simp only [if_true, one_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hq : ∀ q : Fin (d A.1), (∑ m3 : Fin (d A.1), (if (m3 : ℕ) = q then (1 : ℂ) else 0) *
      ∑ m4 : Fin (d A.1), ∑ m5 : Fin (d A.1), (if (m5 : ℕ) = c then 1 else 0) *
        (Lr.f (u :: yr) [p, q] * Lt.f ((m3 : ℕ) :: yt) [m4, m5] * dup.f [p, m4] [b])) =
      ∑ sx : Fin (d A.1), Lr.f (u :: yr) [p, q] * Lt.f ((q : ℕ) :: yt) [sx, c] * dup.f [p, sx] [b] := by
    intro q
    rw [Finset.sum_eq_single q (fun i _ hi => by
      have : (i : ℕ) ≠ q := fun e => hi (Fin.ext e)
      simp [this]) (by simp)]
    simp only [ite_true, one_mul]
    refine Finset.sum_congr rfl fun sx _ => ?_
    rw [Finset.sum_eq_single ⟨c, hc⟩ (fun i _ hi => by
      have : (i : ℕ) ≠ c := fun e => hi (Fin.ext e)
      simp [this]) (by simp)]
    simp
  rw [Finset.sum_congr rfl fun q _ => hq q, Finset.sum_comm]

/-- **The construction (C1) at an equality tensor of the tree**: the equality tensor with the cup of the colour between
its legs, followed by the bent loop maps of the two subtrees side by side, is the bent loop map of the tree. -/
theorem eqBent_eqOn (A : Letter) (dup Lr Lt : NVal) (Ysr Yst : Word) (hds : dup.src = [A]) (hdt : dup.tgt = [A, A])
    (hLrs : Lr.src = [A, A]) (hLrt : Lr.tgt = A :: Ysr) (hLts : Lt.src = [A, A]) (hLtt : Lt.tgt = A :: Yst) :
    NVal.EqOn d
      (NVal.comp d ((NVal.idOn [(A.1, !A.2)]).tensor ((dupCupV d A dup).tensor (NVal.idOn [A])))
        ((bentV d (A.1, !A.2) A Lr Ysr).tensor (bentV d (A.1, !A.2) A Lt Yst)))
      (bentV d (A.1, !A.2) A (NVal.comp d (dup.tensor (NVal.idOn [A]))
        (NVal.comp d ((NVal.idOn [A]).tensor Lt) (Lr.tensor (NVal.idOn Yst)))) (Ysr ++ Yst)) := by
  have hAd : WordNode.dualWord [A] = [(A.1, !A.2)] := rfl
  refine ⟨by simp [NVal.comp, NVal.tensor, NVal.idOn, dupCupV, bentV, hds],
    by simp [NVal.comp, NVal.tensor, NVal.idOn, bentV, NVal.capOf], fun o i ho hi => ?_⟩
  have ht : (NVal.comp d ((NVal.idOn [(A.1, !A.2)]).tensor ((dupCupV d A dup).tensor (NVal.idOn [A])))
      ((bentV d (A.1, !A.2) A Lr Ysr).tensor (bentV d (A.1, !A.2) A Lt Yst))).tgt = Ysr ++ Yst := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, bentV, NVal.capOf]
  have hs : (NVal.comp d ((NVal.idOn [(A.1, !A.2)]).tensor ((dupCupV d A dup).tensor (NVal.idOn [A])))
      ((bentV d (A.1, !A.2) A Lr Ysr).tensor (bentV d (A.1, !A.2) A Lt Yst))).src = [(A.1, !A.2), A, A] := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, dupCupV, hds]
  rw [ht] at ho
  rw [hs] at hi
  obtain ⟨yr, yt, rfl, vyr, vyt⟩ := valid_split _ ho
  obtain ⟨u, r1, hu, h1, rfl⟩ := List.forall₂_cons_left_iff.mp hi
  obtain ⟨b, r2, hb, h2, rfl⟩ := List.forall₂_cons_left_iff.mp h1
  obtain ⟨c, r3, hc, h3, rfl⟩ := List.forall₂_cons_left_iff.mp h2
  obtain rfl := List.forall₂_nil_left_iff.mp h3
  rw [eqDisc_f A dup Lr Lt Ysr Yst hds hdt hLrs hLrt hLts hLtt vyr vyt hu hc]
  rw [bentV_f (A.1, !A.2) A hAd _ (Ysr ++ Yst) (by simp [NVal.comp, NVal.tensor, NVal.idOn, hds])
    (by simp [NVal.comp, NVal.tensor, NVal.idOn, hLrt]) (valid_append_iff.mpr ⟨yr, yt, rfl, vyr, vyt⟩) hu]
  rw [eqLoop_f A dup Lr Lt Ysr Yst hds hdt hLrs hLrt hLts hLtt vyr vyt hc]


end SymPlGH.Paper.Section14Composite
