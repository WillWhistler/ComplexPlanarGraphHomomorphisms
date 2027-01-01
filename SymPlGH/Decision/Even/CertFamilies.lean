module

public import SymPlGH.Decision.Even.CertClosure

@[expose] public section

attribute [local simp] Function.swap

/-!
# The closure identities of the rule families

Section 42 (the rules: the unit, contraction with a piece tensor, appending an old letter,
an unmarked child, a marked child, starting at the mark) with Theorem 42.2. For every rule of the joint rules of
the alphabet of an even certificate, and every tuple of flat list vectors, the stored rule value is the
value of the left side of a closure identity of the augmented shape (`cl_unit` .. `cl_mnode`), hence lies
in the flat span of the receiving list.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even

/-- A parameter that decodes to a decomposition is nonzero and below the number of kinds plus one. -/
theorem decPar_isSome {lay : EvenLayout} {p : ℕ} (hs : (decPar lay p).isSome) : p ≠ 0 ∧ p - 1 < lay.kinds.length := by
  unfold decPar at hs
  split_ifs at hs with h0
  · exact h0
  · exact absurd hs (by simp)

/-- The decoded decomposition of a parameter `p` is `p - 1`. -/
theorem decPar_val {lay : EvenLayout} {p : ℕ} (hs : (decPar lay p).isSome) : ((decPar lay p).map Fin.val).getD 0 = p - 1 := by
  unfold decPar
  rw [dite_eq_left_of_eq_true (eq_true (decPar_isSome hs))]
  rfl


variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} (M : Model (evenAug s lay) A) (Dt : M.WData)
  (h : EvenFlat M.r M.R M.D) (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d)
  (hok : LayOK s lay) (hD : Dt.Matches) (hS : M.SlotsRead) (ht : TrivFlat M.r)
  (hEx : (evenAug s lay).Extra A)
include hok hD hS ht hEx

omit hok hD hS ht hEx in
/-- The code dimension of `o + 1` is the dimension of letter `o`. -/
theorem dimC_succ (o : ℕ) : dimC s (o + 1) = s.dim o := by simp [dimC]

/-- **Appending an old letter.** -/
theorem cl_old (o : (alphaOf M Dt h hP hE lay).Old) (l : List ((alphaOf M Dt h hP hE lay).Kind ⊕
    (alphaOf M Dt h hP hE lay).Old)) (b : ((alphaOf M Dt h hP hE lay).odec o).β) (j : Option (evenAug s lay).Rem)
    (e : ((namesOf M Dt h hP hE).dec (((alphaOf M Dt h hP hE lay).odec o).name b) j).β)
    (hR : FillReach (alphaOf M Dt h hP hE lay) (.inr o :: l)) (V : FM)
    (hV : V ∈ flatL M Dt h hP hE (.inl (.inr (l, j)))) :
    fmul ((numOf M Dt h hP hE lay).hn (((namesOf M Dt h hP hE).dec (((alphaOf M Dt h hP hE lay).odec o).name b) j).name e)).n
        (((numOf M Dt h hP hE lay).hn (((alphaOf M Dt h hP hE lay).odec o).name b)).n * ((numOf M Dt h hP hE lay).hn j).n)
        (((numOf M Dt h hP hE lay).on o).n * ((numOf M Dt h hP hE lay).sig l).n) (DFof M Dt h hP hE _ j e)
        (fkron ((numOf M Dt h hP hE lay).hn (((alphaOf M Dt h hP hE lay).odec o).name b)).n
          ((numOf M Dt h hP hE lay).on o).n ((numOf M Dt h hP hE lay).hn j).n ((numOf M Dt h hP hE lay).sig l).n
          (BFof M Dt h hP hE o b) V) ∈
      FSpan (flatL M Dt h hP hE (.inl (.inr (.inr o :: l,
        ((namesOf M Dt h hP hE).dec (((alphaOf M Dt h hP hE lay).odec o).name b) j).name e)))) := by
  obtain ⟨m, hm, rfl⟩ := mem_flatL M Dt h hP hE hV
  obtain ⟨tb, htb, hbl, htb1, hevb⟩ := odec_at M Dt h hP hE hok hD hS ht o b
  obtain ⟨te, hte, hel, hte1, heve⟩ := dec_at M Dt h hP hE hok hD hS ht _ j e
  have hkIn := keyOf_mem M Dt h hP hE hok (.inl (.inr (l, j))) (FillReach.tail hR)
  have hkOut := keyOf_mem M Dt h hP hE hok (.inl (.inr (.inr o :: l,
    ((namesOf M Dt h hP hE).dec (((alphaOf M Dt h hP hE lay).odec o).name b) j).name e))) hR
  have hev := Ev.mul heve (Ev.kron hevb (ev_listSlot (A := A) hkIn hm)) (by
    rw [htb1]; rfl)
  have hmem : (bin te.2 (bin tb.2 (slotTok (listSlot s lay (keyOf M Dt h hP hE (.inl (.inr (l, j)))) m)) 3) 2,
      keyOf M Dt h hP hE (.inl (.inr (.inr o :: l,
        ((namesOf M Dt h hP hE).dec (((alphaOf M Dt h hP hE lay).odec o).name b) j).name e)))) ∈ preIds s lay := by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(2 * o.val + 1) :: sigCode (s := evenAug s lay) l,
      sigCode_mem_fills M Dt h hP hE hok hR, ?_⟩)
    have h1 : (2 * o.val + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * o.val + 1) / 2 = o.val := by omega
    simp only [idsFill, h1, h2, ↓reduceIte, idsOld]
    refine List.mem_flatMap.mpr ⟨b.val, List.mem_range.mpr hbl, List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨(evenAug s lay).ocode j, ocode_mem_names j, List.mem_flatMap.mpr ⟨e.val, ?_, List.mem_map.mpr
      ⟨listSlot s lay (keyOf M Dt h hP hE (.inl (.inr (l, j)))) m, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩,
       ?_⟩⟩⟩)⟩
    · simp only [htb, htb1]; exact List.mem_range.mpr hel
    · simp only [htb, htb1, hte]
      simp only [keyOf, sigCode, List.map_cons, slotCode, hte1]
      rfl
  refine mem_fspan_of_preIds A hEx hmem hkOut (hev.congr ?_)
  have hs1 : (2 * o.val + 1) % 2 ≠ 0 := by omega
  have hs2 : (2 * o.val + 1) / 2 = o.val := by omega
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [keyOf, rowsK, hte1]; rfl
  · simp only [keyOf, colsK, rowsK, Nat.reduceMod, one_ne_zero, ↓reduceIte]
    show dimC s (o.val + 1) * sigSz s lay (sigCode (s := evenAug s lay) l) =
      slotSz s lay (2 * o.val + 1) * sigSz s lay (sigCode (s := evenAug s lay) l)
    simp only [slotSz, hs1, hs2, ↓reduceIte, dimC_succ]
  · simp only [hn_n M Dt h hP hE hok, on_n M Dt h hP hE hok, sig_n M Dt h hP hE hok, ← htb1, ← hte1,
      dimC_succ, fOps, keyOf, rowsK, colsK, Nat.reduceMod, one_ne_zero, ↓reduceIte, Nat.one_lt_two]

/-- **Appending an old letter before the mark.** -/
theorem cl_oldM (o : (alphaOf M Dt h hP hE lay).Old) (l : List ((alphaOf M Dt h hP hE lay).Kind ⊕
    (alphaOf M Dt h hP hE lay).Old)) (b : ((alphaOf M Dt h hP hE lay).odec o).β) (i j : Option (evenAug s lay).Rem)
    (e : ((namesOf M Dt h hP hE).dec (((alphaOf M Dt h hP hE lay).odec o).name b) i).β)
    (hR : FillReach (alphaOf M Dt h hP hE lay) (.inr o :: l)) (V : FM)
    (hV : V ∈ flatL M Dt h hP hE (.inr (.inr (l, i, j)))) :
    fmul (((numOf M Dt h hP hE lay).hn (((namesOf M Dt h hP hE).dec (((alphaOf M Dt h hP hE lay).odec o).name b) i).name e)).n *
          (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).prod ((numOf M Dt h hP hE lay).hn j)).n)
        (((numOf M Dt h hP hE lay).hn (((alphaOf M Dt h hP hE lay).odec o).name b)).n * ((numOf M Dt h hP hE lay).hn i).n *
          (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).prod ((numOf M Dt h hP hE lay).hn j)).n)
        (((numOf M Dt h hP hE lay).on o).n * ((numOf M Dt h hP hE lay).sig l).n)
        (fkron ((numOf M Dt h hP hE lay).hn (((namesOf M Dt h hP hE).dec (((alphaOf M Dt h hP hE lay).odec o).name b) i).name e)).n
          (((numOf M Dt h hP hE lay).hn (((alphaOf M Dt h hP hE lay).odec o).name b)).n * ((numOf M Dt h hP hE lay).hn i).n)
          (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).prod ((numOf M Dt h hP hE lay).hn j)).n
          (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).prod ((numOf M Dt h hP hE lay).hn j)).n
          (DFof M Dt h hP hE _ i e)
          (fid (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).prod ((numOf M Dt h hP hE lay).hn j)).n))
        (fkron ((numOf M Dt h hP hE lay).hn (((alphaOf M Dt h hP hE lay).odec o).name b)).n ((numOf M Dt h hP hE lay).on o).n
          (((numOf M Dt h hP hE lay).hn i).n *
            (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).prod ((numOf M Dt h hP hE lay).hn j)).n)
          ((numOf M Dt h hP hE lay).sig l).n (BFof M Dt h hP hE o b) V) ∈
      FSpan (flatL M Dt h hP hE (.inr (.inr (.inr o :: l,
        ((namesOf M Dt h hP hE).dec (((alphaOf M Dt h hP hE lay).odec o).name b) i).name e, j)))) := by
  obtain ⟨m, hm, rfl⟩ := mem_flatL M Dt h hP hE hV
  obtain ⟨tb, htb, hbl, htb1, hevb⟩ := odec_at M Dt h hP hE hok hD hS ht o b
  obtain ⟨te, hte, hel, hte1, heve⟩ := dec_at M Dt h hP hE hok hD hS ht _ i e
  have hkIn := keyOf_mem M Dt h hP hE hok (.inr (.inr (l, i, j))) (FillReach.tail hR)
  have hkOut := keyOf_mem M Dt h hP hE hok (.inr (.inr (.inr o :: l,
    ((namesOf M Dt h hP hE).dec (((alphaOf M Dt h hP hE lay).odec o).name b) i).name e, j))) hR
  have hev := Ev.mul (Ev.kron heve (ev_id (o := fOps ((evenAug s lay).mat A)) (rows := (evenAug s lay).rows)
    (cols := (evenAug s lay).cols) (lay.P * dimC s ((evenAug s lay).ocode j))))
    (Ev.kron hevb (ev_listSlot (A := A) hkIn hm)) (by
      simp only [htb1, keyOf, rowsK, Nat.reduceLT, ↓reduceIte]; ring)
  have hmem : (bin (bin te.2 [(1, lay.P * dimC s ((evenAug s lay).ocode j), 0)] 3)
      (bin tb.2 (slotTok (listSlot s lay (keyOf M Dt h hP hE (.inr (.inr (l, i, j)))) m)) 3) 2,
      keyOf M Dt h hP hE (.inr (.inr (.inr o :: l,
        ((namesOf M Dt h hP hE).dec (((alphaOf M Dt h hP hE lay).odec o).name b) i).name e, j)))) ∈ preIds s lay := by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(2 * o.val + 1) :: sigCode (s := evenAug s lay) l,
      sigCode_mem_fills M Dt h hP hE hok hR, ?_⟩)
    have h1 : (2 * o.val + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * o.val + 1) / 2 = o.val := by omega
    simp only [idsFill, h1, h2, ↓reduceIte, idsOld]
    refine List.mem_flatMap.mpr ⟨b.val, List.mem_range.mpr hbl, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(evenAug s lay).ocode i, ocode_mem_names i, List.mem_flatMap.mpr ⟨(evenAug s lay).ocode j, ocode_mem_names j,
      List.mem_flatMap.mpr ⟨e.val, ?_, List.mem_map.mpr
      ⟨listSlot s lay (keyOf M Dt h hP hE (.inr (.inr (l, i, j)))) m, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩,
       ?_⟩⟩⟩⟩)⟩
    · simp only [htb, htb1]; exact List.mem_range.mpr hel
    · simp only [htb, htb1, hte]
      simp only [keyOf, sigCode, List.map_cons, slotCode, hte1]
      rfl
  refine mem_fspan_of_preIds A hEx hmem hkOut (hev.congr ?_)
  have hs1 : (2 * o.val + 1) % 2 ≠ 0 := by omega
  have hs2 : (2 * o.val + 1) / 2 = o.val := by omega
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [keyOf, rowsK, hte1, Nat.reduceLT, ↓reduceIte]
  · simp only [keyOf, colsK, rowsK, Nat.reduceMod, one_ne_zero, ↓reduceIte]
    show dimC s (o.val + 1) * sigSz s lay (sigCode (s := evenAug s lay) l) =
      slotSz s lay (2 * o.val + 1) * sigSz s lay (sigCode (s := evenAug s lay) l)
    simp only [slotSz, hs1, hs2, ↓reduceIte, dimC_succ]
  · simp only [hn_n M Dt h hP hE hok, on_n M Dt h hP hE hok, sig_n M Dt h hP hE hok, ← htb1, ← hte1,
      dimC_succ, fOps, keyOf, rowsK, colsK, Nat.reduceMod, one_ne_zero, ↓reduceIte, Nat.reduceLT, Num.prod,
      pn_mk, EvenLayout.P]

/-- **Appending an unmarked child.** -/
theorem cl_child (k : (alphaOf M Dt h hP hE lay).Kind) (l : List ((alphaOf M Dt h hP hE lay).Kind ⊕
    (alphaOf M Dt h hP hE lay).Old)) (i j : Option (evenAug s lay).Rem) (e : ((namesOf M Dt h hP hE).dec i j).β)
    (hR : FillReach (alphaOf M Dt h hP hE lay) (.inl k :: l)) (V : FM)
    (hV : V ∈ flatL M Dt h hP hE (.inl (.inl (some k, i)))) (W : FM)
    (hW : W ∈ flatL M Dt h hP hE (.inl (.inr (l, j)))) :
    fmul ((numOf M Dt h hP hE lay).hn (((namesOf M Dt h hP hE).dec i j).name e)).n
        (((numOf M Dt h hP hE lay).hn i).n * ((numOf M Dt h hP hE lay).hn j).n)
        (((numOf M Dt h hP hE lay).pn k).n * ((numOf M Dt h hP hE lay).sig l).n) (DFof M Dt h hP hE i j e)
        (fkron ((numOf M Dt h hP hE lay).hn i).n ((numOf M Dt h hP hE lay).pn k).n ((numOf M Dt h hP hE lay).hn j).n
          ((numOf M Dt h hP hE lay).sig l).n V W) ∈
      FSpan (flatL M Dt h hP hE (.inl (.inr (.inl k :: l, ((namesOf M Dt h hP hE).dec i j).name e)))) := by
  obtain ⟨m, hm, rfl⟩ := mem_flatL M Dt h hP hE hV
  obtain ⟨m', hm', rfl⟩ := mem_flatL M Dt h hP hE hW
  obtain ⟨te, hte, hel, hte1, heve⟩ := dec_at M Dt h hP hE hok hD hS ht i j e
  have hkV := keyOf_mem M Dt h hP hE hok (.inl (.inl (some k, i))) rfl
  have hkW := keyOf_mem M Dt h hP hE hok (.inl (.inr (l, j))) (FillReach.tail hR)
  have hkOut := keyOf_mem M Dt h hP hE hok (.inl (.inr (.inl k :: l, ((namesOf M Dt h hP hE).dec i j).name e))) hR
  have hev := Ev.mul heve (Ev.kron (ev_listSlot (A := A) hkV hm) (ev_listSlot (A := A) hkW hm')) (by
    simp only [keyOf, rowsK, Nat.reduceLT, ↓reduceIte])
  have hmem : (bin te.2 (bin (slotTok (listSlot s lay (keyOf M Dt h hP hE (.inl (.inl (some k, i)))) m))
      (slotTok (listSlot s lay (keyOf M Dt h hP hE (.inl (.inr (l, j)))) m')) 3) 2,
      keyOf M Dt h hP hE (.inl (.inr (.inl k :: l, ((namesOf M Dt h hP hE).dec i j).name e)))) ∈ preIds s lay := by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(2 * k.val) :: sigCode (s := evenAug s lay) l,
      sigCode_mem_fills M Dt h hP hE hok hR, ?_⟩)
    have h1 : (2 * k.val) % 2 = 0 := by omega
    have h2 : (2 * k.val) / 2 = k.val := by omega
    simp only [idsFill, h1, h2, ↓reduceIte, idsChild]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨(evenAug s lay).ocode i, ocode_mem_names i, List.mem_flatMap.mpr ⟨(evenAug s lay).ocode j, ocode_mem_names j,
      List.mem_flatMap.mpr ⟨e.val, List.mem_range.mpr hel, List.mem_flatMap.mpr
      ⟨listSlot s lay (keyOf M Dt h hP hE (.inl (.inl (some k, i)))) m, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩,
       List.mem_map.mpr ⟨listSlot s lay (keyOf M Dt h hP hE (.inl (.inr (l, j)))) m',
        List.mem_map.mpr ⟨m', List.mem_range.mpr hm', rfl⟩, ?_⟩⟩⟩⟩⟩)))
    simp only [hte, keyOf, sigCode, List.map_cons, slotCode, hte1]
    rfl
  refine mem_fspan_of_preIds A hEx hmem hkOut (hev.congr ?_)
  have hs1 : (2 * k.val) % 2 = 0 := by omega
  have hs2 : (2 * k.val) / 2 = k.val := by omega
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [keyOf, rowsK, hte1]; rfl
  · simp only [keyOf, colsK, rowsK, Nat.reduceMod, one_ne_zero, ↓reduceIte]
    show lay.kd k.val * sigSz s lay (sigCode (s := evenAug s lay) l) =
      slotSz s lay (2 * k.val) * sigSz s lay (sigCode (s := evenAug s lay) l)
    simp only [slotSz, hs1, hs2, ↓reduceIte]
  · simp only [hn_n M Dt h hP hE hok, sig_n M Dt h hP hE hok, ← hte1, fOps, keyOf, rowsK, colsK, Nat.reduceMod,
      one_ne_zero, ↓reduceIte, Nat.reduceLT, pn_n, Option.map_some, Option.getD_some]
    rfl

/-- **Appending an unmarked child before the mark.** -/
theorem cl_childU (k : (alphaOf M Dt h hP hE lay).Kind) (l : List ((alphaOf M Dt h hP hE lay).Kind ⊕
    (alphaOf M Dt h hP hE lay).Old)) (i i' j : Option (evenAug s lay).Rem) (e : ((namesOf M Dt h hP hE).dec i i').β)
    (hR : FillReach (alphaOf M Dt h hP hE lay) (.inl k :: l)) (V : FM)
    (hV : V ∈ flatL M Dt h hP hE (.inl (.inl (some k, i)))) (W : FM)
    (hW : W ∈ flatL M Dt h hP hE (.inr (.inr (l, i', j)))) :
    fmul (((numOf M Dt h hP hE lay).hn (((namesOf M Dt h hP hE).dec i i').name e)).n *
          (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).prod ((numOf M Dt h hP hE lay).hn j)).n)
        (((numOf M Dt h hP hE lay).hn i).n * ((numOf M Dt h hP hE lay).hn i').n *
          (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).prod ((numOf M Dt h hP hE lay).hn j)).n)
        (((numOf M Dt h hP hE lay).pn k).n * ((numOf M Dt h hP hE lay).sig l).n)
        (fkron ((numOf M Dt h hP hE lay).hn (((namesOf M Dt h hP hE).dec i i').name e)).n
          (((numOf M Dt h hP hE lay).hn i).n * ((numOf M Dt h hP hE lay).hn i').n)
          (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).prod ((numOf M Dt h hP hE lay).hn j)).n
          (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).prod ((numOf M Dt h hP hE lay).hn j)).n
          (DFof M Dt h hP hE i i' e)
          (fid (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).prod ((numOf M Dt h hP hE lay).hn j)).n))
        (fkron ((numOf M Dt h hP hE lay).hn i).n ((numOf M Dt h hP hE lay).pn k).n
          (((numOf M Dt h hP hE lay).hn i').n *
            (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).prod ((numOf M Dt h hP hE lay).hn j)).n)
          ((numOf M Dt h hP hE lay).sig l).n V W) ∈
      FSpan (flatL M Dt h hP hE (.inr (.inr (.inl k :: l, ((namesOf M Dt h hP hE).dec i i').name e, j)))) := by
  obtain ⟨m, hm, rfl⟩ := mem_flatL M Dt h hP hE hV
  obtain ⟨m', hm', rfl⟩ := mem_flatL M Dt h hP hE hW
  obtain ⟨te, hte, hel, hte1, heve⟩ := dec_at M Dt h hP hE hok hD hS ht i i' e
  have hkV := keyOf_mem M Dt h hP hE hok (.inl (.inl (some k, i))) rfl
  have hkW := keyOf_mem M Dt h hP hE hok (.inr (.inr (l, i', j))) (FillReach.tail hR)
  have hkOut := keyOf_mem M Dt h hP hE hok (.inr (.inr (.inl k :: l, ((namesOf M Dt h hP hE).dec i i').name e, j))) hR
  have hev := Ev.mul (Ev.kron heve (ev_id (o := fOps ((evenAug s lay).mat A)) (rows := (evenAug s lay).rows)
    (cols := (evenAug s lay).cols) (lay.P * dimC s ((evenAug s lay).ocode j))))
    (Ev.kron (ev_listSlot (A := A) hkV hm) (ev_listSlot (A := A) hkW hm')) (by
      simp only [keyOf, rowsK, Nat.reduceLT, ↓reduceIte, Nat.lt_irrefl]; ring)
  have hmem : (bin (bin te.2 [(1, lay.P * dimC s ((evenAug s lay).ocode j), 0)] 3)
      (bin (slotTok (listSlot s lay (keyOf M Dt h hP hE (.inl (.inl (some k, i)))) m))
      (slotTok (listSlot s lay (keyOf M Dt h hP hE (.inr (.inr (l, i', j)))) m')) 3) 2,
      keyOf M Dt h hP hE (.inr (.inr (.inl k :: l, ((namesOf M Dt h hP hE).dec i i').name e, j)))) ∈ preIds s lay := by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(2 * k.val) :: sigCode (s := evenAug s lay) l,
      sigCode_mem_fills M Dt h hP hE hok hR, ?_⟩)
    have h1 : (2 * k.val) % 2 = 0 := by omega
    have h2 : (2 * k.val) / 2 = k.val := by omega
    simp only [idsFill, h1, h2, ↓reduceIte, idsChild]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(evenAug s lay).ocode i, ocode_mem_names i, List.mem_flatMap.mpr ⟨(evenAug s lay).ocode i', ocode_mem_names i',
      List.mem_flatMap.mpr ⟨(evenAug s lay).ocode j, ocode_mem_names j,
      List.mem_flatMap.mpr ⟨e.val, List.mem_range.mpr hel, List.mem_flatMap.mpr
      ⟨listSlot s lay (keyOf M Dt h hP hE (.inl (.inl (some k, i)))) m, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩,
       List.mem_map.mpr ⟨listSlot s lay (keyOf M Dt h hP hE (.inr (.inr (l, i', j)))) m',
        List.mem_map.mpr ⟨m', List.mem_range.mpr hm', rfl⟩, ?_⟩⟩⟩⟩⟩⟩)))
    simp only [hte, keyOf, sigCode, List.map_cons, slotCode, hte1]
    rfl
  refine mem_fspan_of_preIds A hEx hmem hkOut (hev.congr ?_)
  have hs1 : (2 * k.val) % 2 = 0 := by omega
  have hs2 : (2 * k.val) / 2 = k.val := by omega
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [keyOf, rowsK, hte1, Nat.reduceLT, ↓reduceIte, Nat.lt_irrefl]
  · simp only [keyOf, colsK, rowsK, Nat.reduceMod, one_ne_zero, ↓reduceIte]
    show lay.kd k.val * sigSz s lay (sigCode (s := evenAug s lay) l) =
      slotSz s lay (2 * k.val) * sigSz s lay (sigCode (s := evenAug s lay) l)
    simp only [slotSz, hs1, hs2, ↓reduceIte]
  · simp only [hn_n M Dt h hP hE hok, sig_n M Dt h hP hE hok, ← hte1, fOps, keyOf, rowsK, colsK, Nat.reduceMod,
      one_ne_zero, ↓reduceIte, Nat.reduceLT, pn_n, Option.map_some, Option.getD_some, Num.prod, pn_mk,
      EvenLayout.P, Nat.lt_irrefl]
    rfl

/-- **Appending an unmarked rest after a marked child.** -/
theorem cl_childM (k : (alphaOf M Dt h hP hE lay).Kind) (l : List ((alphaOf M Dt h hP hE lay).Kind ⊕
    (alphaOf M Dt h hP hE lay).Old)) (i j j' : Option (evenAug s lay).Rem) (e : ((namesOf M Dt h hP hE).dec j j').β)
    (hR : FillReach (alphaOf M Dt h hP hE lay) (.inl k :: l)) (V : FM)
    (hV : V ∈ flatL M Dt h hP hE (.inr (.inl (some k, i, j)))) (W : FM)
    (hW : W ∈ flatL M Dt h hP hE (.inl (.inr (l, j')))) :
    fmul (((numOf M Dt h hP hE lay).hn i).n * ((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).n *
          ((numOf M Dt h hP hE lay).hn (((namesOf M Dt h hP hE).dec j j').name e)).n)
        (((numOf M Dt h hP hE lay).hn i).n * ((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).n *
          (((numOf M Dt h hP hE lay).hn j).n * ((numOf M Dt h hP hE lay).hn j').n))
        (((numOf M Dt h hP hE lay).pn k).n * ((numOf M Dt h hP hE lay).sig l).n)
        (fkron (((numOf M Dt h hP hE lay).hn i).n * ((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).n)
          (((numOf M Dt h hP hE lay).hn i).n * ((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).n)
          ((numOf M Dt h hP hE lay).hn (((namesOf M Dt h hP hE).dec j j').name e)).n
          (((numOf M Dt h hP hE lay).hn j).n * ((numOf M Dt h hP hE lay).hn j').n)
          (fid (((numOf M Dt h hP hE lay).hn i).n * ((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).n))
          (DFof M Dt h hP hE j j' e))
        (fkron (((numOf M Dt h hP hE lay).hn i).n * (((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).n *
          ((numOf M Dt h hP hE lay).hn j).n)) ((numOf M Dt h hP hE lay).pn k).n ((numOf M Dt h hP hE lay).hn j').n
          ((numOf M Dt h hP hE lay).sig l).n V W) ∈
      FSpan (flatL M Dt h hP hE (.inr (.inr (.inl k :: l, i, ((namesOf M Dt h hP hE).dec j j').name e)))) := by
  obtain ⟨m, hm, rfl⟩ := mem_flatL M Dt h hP hE hV
  obtain ⟨m', hm', rfl⟩ := mem_flatL M Dt h hP hE hW
  obtain ⟨te, hte, hel, hte1, heve⟩ := dec_at M Dt h hP hE hok hD hS ht j j' e
  have hkV := keyOf_mem M Dt h hP hE hok (.inr (.inl (some k, i, j))) rfl
  have hkW := keyOf_mem M Dt h hP hE hok (.inl (.inr (l, j'))) (FillReach.tail hR)
  have hkOut := keyOf_mem M Dt h hP hE hok (.inr (.inr (.inl k :: l, i, ((namesOf M Dt h hP hE).dec j j').name e))) hR
  have hev := Ev.mul (Ev.kron (ev_id (o := fOps ((evenAug s lay).mat A)) (rows := (evenAug s lay).rows)
    (cols := (evenAug s lay).cols) (dimC s ((evenAug s lay).ocode i) * lay.P)) heve)
    (Ev.kron (ev_listSlot (A := A) hkV hm) (ev_listSlot (A := A) hkW hm')) (by
      simp only [keyOf, rowsK, Nat.reduceLT, ↓reduceIte, Nat.lt_irrefl]; ring)
  have hmem : (bin (bin [(1, dimC s ((evenAug s lay).ocode i) * lay.P, 0)] te.2 3)
      (bin (slotTok (listSlot s lay (keyOf M Dt h hP hE (.inr (.inl (some k, i, j)))) m))
      (slotTok (listSlot s lay (keyOf M Dt h hP hE (.inl (.inr (l, j')))) m')) 3) 2,
      keyOf M Dt h hP hE (.inr (.inr (.inl k :: l, i, ((namesOf M Dt h hP hE).dec j j').name e)))) ∈ preIds s lay := by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(2 * k.val) :: sigCode (s := evenAug s lay) l,
      sigCode_mem_fills M Dt h hP hE hok hR, ?_⟩)
    have h1 : (2 * k.val) % 2 = 0 := by omega
    have h2 : (2 * k.val) / 2 = k.val := by omega
    simp only [idsFill, h1, h2, ↓reduceIte, idsChild]
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(evenAug s lay).ocode i, ocode_mem_names i, List.mem_flatMap.mpr ⟨(evenAug s lay).ocode j, ocode_mem_names j,
      List.mem_flatMap.mpr ⟨(evenAug s lay).ocode j', ocode_mem_names j',
      List.mem_flatMap.mpr ⟨e.val, List.mem_range.mpr hel, List.mem_flatMap.mpr
      ⟨listSlot s lay (keyOf M Dt h hP hE (.inr (.inl (some k, i, j)))) m, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩,
       List.mem_map.mpr ⟨listSlot s lay (keyOf M Dt h hP hE (.inl (.inr (l, j')))) m',
        List.mem_map.mpr ⟨m', List.mem_range.mpr hm', rfl⟩, ?_⟩⟩⟩⟩⟩⟩))
    simp only [hte, keyOf, sigCode, List.map_cons, slotCode, hte1]
    rfl
  refine mem_fspan_of_preIds A hEx hmem hkOut (hev.congr ?_)
  have hs1 : (2 * k.val) % 2 = 0 := by omega
  have hs2 : (2 * k.val) / 2 = k.val := by omega
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [keyOf, rowsK, hte1, Nat.reduceLT, ↓reduceIte, Nat.lt_irrefl]; ring
  · simp only [keyOf, colsK, rowsK, Nat.reduceMod, one_ne_zero, ↓reduceIte]
    show lay.kd k.val * sigSz s lay (sigCode (s := evenAug s lay) l) =
      slotSz s lay (2 * k.val) * sigSz s lay (sigCode (s := evenAug s lay) l)
    simp only [slotSz, hs1, hs2, ↓reduceIte]
  · simp only [hn_n M Dt h hP hE hok, sig_n M Dt h hP hE hok, ← hte1, fOps, keyOf, rowsK, colsK, Nat.reduceMod,
      one_ne_zero, ↓reduceIte, Nat.reduceLT, pn_n, Option.map_some, Option.getD_some, pn_mk,
      EvenLayout.P, Nat.lt_irrefl]
    rfl

/-- **The unit rule.** -/
theorem cl_unit : fid 1 ∈ FSpan (flatL M Dt h hP hE (.inl (.inr ([], (namesOf M Dt h hP hE).zero)))) := by
  have hk := keyOf_mem M Dt h hP hE hok (.inl (.inr ([], (namesOf M Dt h hP hE).zero))) (Or.inl rfl)
  refine mem_fspan_of_preIds A hEx (lhs := [(1, 1, 0)]) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_singleton.mpr rfl))) hk ((ev_id 1).congr ?_)
  rfl

/-- **Starting at the mark.** -/
theorem cl_mark (l : List ((alphaOf M Dt h hP hE lay).Kind ⊕ (alphaOf M Dt h hP hE lay).Old))
    (j : Option (evenAug s lay).Rem) (hR : FillReach (alphaOf M Dt h hP hE lay) (.inl (mkOf M Dt h hP hE hok) :: l))
    (V : FM) (hV : V ∈ flatL M Dt h hP hE (.inl (.inr (l, j)))) :
    fkron ((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).n ((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).n
        ((numOf M Dt h hP hE lay).hn j).n ((numOf M Dt h hP hE lay).sig l).n
        (fid ((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).n) V ∈
      FSpan (flatL M Dt h hP hE (.inr (.inr (.inl (mkOf M Dt h hP hE hok) :: l, (namesOf M Dt h hP hE).zero, j)))) := by
  obtain ⟨m, hm, rfl⟩ := mem_flatL M Dt h hP hE hV
  have hkIn := keyOf_mem M Dt h hP hE hok (.inl (.inr (l, j))) (FillReach.tail hR)
  have hkOut := keyOf_mem M Dt h hP hE hok
    (.inr (.inr (.inl (mkOf M Dt h hP hE hok) :: l, (namesOf M Dt h hP hE).zero, j))) hR
  have hev := Ev.kron (ev_id (o := fOps ((evenAug s lay).mat A)) (rows := (evenAug s lay).rows)
    (cols := (evenAug s lay).cols) lay.P) (ev_listSlot (A := A) hkIn hm)
  have hmem : (bin [(1, lay.P, 0)] (slotTok (listSlot s lay (keyOf M Dt h hP hE (.inl (.inr (l, j)))) m)) 3,
      keyOf M Dt h hP hE (.inr (.inr (.inl (mkOf M Dt h hP hE hok) :: l, (namesOf M Dt h hP hE).zero, j)))) ∈
      preIds s lay := by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(2 * lay.mk) :: sigCode (s := evenAug s lay) l,
      sigCode_mem_fills M Dt h hP hE hok hR, ?_⟩)
    have h1 : (2 * lay.mk) % 2 = 0 := by omega
    have h2 : (2 * lay.mk) / 2 = lay.mk := by omega
    simp only [idsFill, h1, h2, ↓reduceIte, idsChild]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(evenAug s lay).ocode j, ocode_mem_names j,
      List.mem_map.mpr ⟨listSlot s lay (keyOf M Dt h hP hE (.inl (.inr (l, j)))) m,
        List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, rfl⟩⟩)
  refine mem_fspan_of_preIds A hEx hmem hkOut (hev.congr ?_)
  have hs1 : (2 * lay.mk) % 2 = 0 := by omega
  have hs2 : (2 * lay.mk) / 2 = lay.mk := by omega
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [keyOf, rowsK, Nat.reduceLT, ↓reduceIte, Nat.lt_irrefl]
    show lay.P * dimC s ((evenAug s lay).ocode j) = dimC s 0 * (lay.P * dimC s ((evenAug s lay).ocode j))
    rw [dimC_zero, one_mul]
  · simp only [keyOf, colsK, Nat.reduceMod, one_ne_zero, ↓reduceIte]
    show lay.P * sigSz s lay (sigCode (s := evenAug s lay) l) =
      slotSz s lay (2 * lay.mk) * sigSz s lay (sigCode (s := evenAug s lay) l)
    simp only [slotSz, hs1, hs2, ↓reduceIte, EvenLayout.P]
  · simp only [hn_n M Dt h hP hE hok, sig_n M Dt h hP hE hok, fOps, keyOf, rowsK, colsK, Nat.reduceMod,
      one_ne_zero, ↓reduceIte, Nat.reduceLT, pn_mk, EvenLayout.P]

/-- The flat transposed tensor of a piece. -/
def TFof (π : (alphaOf M Dt h hP hE lay).Piece) : FM := (evenAug s lay).mat A (pslot (lay.pieces.get π))

/-- **Contraction with a piece tensor.** -/
theorem cl_node (π : (alphaOf M Dt h hP hE lay).Piece) (i : Option (evenAug s lay).Rem)
    (hs : ((alphaOf M Dt h hP hE lay).parent π).isSome) (V : FM)
    (hV : V ∈ flatL M Dt h hP hE (.inl (.inr ((alphaOf M Dt h hP hE lay).sig π, i)))) :
    fmul ((numOf M Dt h hP hE lay).hn i).n ((numOf M Dt h hP hE lay).sig ((alphaOf M Dt h hP hE lay).sig π)).n
        ((numOf M Dt h hP hE lay).po ((alphaOf M Dt h hP hE lay).parent π)).n V (TFof M Dt h hP hE π) ∈
      FSpan (flatL M Dt h hP hE (.inl (.inl ((alphaOf M Dt h hP hE lay).parent π, i)))) := by
  have hpm := List.get_mem lay.pieces π
  have hps := decPar_isSome hs
  have hsig := sigCode_sig M Dt h hP hE hok π
  have hkey : keyOf M Dt h hP hE (.inl (.inr ((alphaOf M Dt h hP hE lay).sig π, i))) =
      (1, 0, (lay.pieces.get π).2.1, (evenAug s lay).ocode i, 0) := by
    show (1, 0, sigCode _, _, 0) = _
    erw [hsig]
  have hkey' : keyOf M Dt h hP hE (.inl (.inl ((alphaOf M Dt h hP hE lay).parent π, i))) =
      (0, (lay.pieces.get π).1 - 1, [], (evenAug s lay).ocode i, 0) := by
    show (0, ((decPar lay (lay.pieces.get π).1).map Fin.val).getD 0, [], _, 0) = _
    rw [decPar_val hs]
  have hkIn := keyOf_mem M Dt h hP hE hok (.inl (.inr ((alphaOf M Dt h hP hE lay).sig π, i))) (FillReach.sig π)
  have hkOut := keyOf_mem M Dt h hP hE hok (.inl (.inl ((alphaOf M Dt h hP hE lay).parent π, i))) hs
  rw [hkey] at hkIn
  rw [hkey'] at hkOut
  have hV' : V ∈ (listSlots s lay (1, 0, (lay.pieces.get π).2.1, (evenAug s lay).ocode i, 0)).map
      ((evenAug s lay).mat A) := by rw [← hkey]; exact hV
  show _ ∈ FSpan ((listSlots s lay (keyOf M Dt h hP hE (.inl (.inl ((alphaOf M Dt h hP hE lay).parent π, i))))).map
    ((evenAug s lay).mat A))
  rw [hkey']
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hV'
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
  have hm' := List.mem_range.mp hm
  have hrow : (evenAug s lay).rows (pslot (lay.pieces.get π)) = sigSz s lay (lay.pieces.get π).2.1 := by
    rw [evenAug_rows_old s lay (hok.slotIdx _ hpm), hok.rows _ hpm]
  have hcol : (evenAug s lay).cols (pslot (lay.pieces.get π)) = parSz lay (lay.pieces.get π).1 := by
    rw [evenAug_cols_old s lay (hok.slotIdx _ hpm), hok.cols _ hpm]
  have hev := Ev.mul (ev_listSlot (A := A) hkIn hm') (ev_slot (o := fOps ((evenAug s lay).mat A))
    (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols) (pslot (lay.pieces.get π))) (by
      rw [hrow]; rfl)
  have hmem : (bin (slotTok (listSlot s lay (1, 0, (lay.pieces.get π).2.1, (evenAug s lay).ocode i, 0) m))
      (slotTok (pslot (lay.pieces.get π))) 2, ((0, (lay.pieces.get π).1 - 1, [], (evenAug s lay).ocode i, 0) : Key)) ∈
      preIds s lay := by
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hpm, ?_⟩))
    simp only [hps.1, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨(evenAug s lay).ocode i, ocode_mem_names i, List.mem_append_left _
      (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, rfl⟩)⟩
  refine mem_fspan_of_preIds A hEx hmem hkOut (hev.congr ?_)
  simp only [Prod.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hcol]; simp only [colsK, Nat.reduceMod, ↓reduceIte, parSz, hps.1]
  · rw [hcol, hn_n M Dt h hP hE hok, sig_n M Dt h hP hE hok,
      show ((alphaOf M Dt h hP hE lay).parent π) = decPar lay (lay.pieces.get π).1 from rfl,
      po_n M Dt h hP hE _ (hok.parent _ hpm)]
    erw [hsig]
    rfl

/-- **Contraction of a marked fill with a piece tensor.** -/
theorem cl_mnode (π : (alphaOf M Dt h hP hE lay).Piece) (i j : Option (evenAug s lay).Rem)
    (hs : ((alphaOf M Dt h hP hE lay).parent π).isSome) (V : FM)
    (hV : V ∈ flatL M Dt h hP hE (.inr (.inr ((alphaOf M Dt h hP hE lay).sig π, i, j)))) :
    fmul ((numOf M Dt h hP hE lay).mcols (mkOf M Dt h hP hE hok) i j).n
        ((numOf M Dt h hP hE lay).sig ((alphaOf M Dt h hP hE lay).sig π)).n
        ((numOf M Dt h hP hE lay).po ((alphaOf M Dt h hP hE lay).parent π)).n V (TFof M Dt h hP hE π) ∈
      FSpan (flatL M Dt h hP hE (.inr (.inl ((alphaOf M Dt h hP hE lay).parent π, i, j)))) := by
  have hpm := List.get_mem lay.pieces π
  have hps := decPar_isSome hs
  have hsig := sigCode_sig M Dt h hP hE hok π
  have hkey : keyOf M Dt h hP hE (.inr (.inr ((alphaOf M Dt h hP hE lay).sig π, i, j))) =
      (3, 0, (lay.pieces.get π).2.1, (evenAug s lay).ocode i, (evenAug s lay).ocode j) := by
    show (3, 0, sigCode _, _, _) = _
    erw [hsig]
  have hkey' : keyOf M Dt h hP hE (.inr (.inl ((alphaOf M Dt h hP hE lay).parent π, i, j))) =
      (2, (lay.pieces.get π).1 - 1, [], (evenAug s lay).ocode i, (evenAug s lay).ocode j) := by
    show (2, ((decPar lay (lay.pieces.get π).1).map Fin.val).getD 0, [], _, _) = _
    rw [decPar_val hs]
  have hkIn := keyOf_mem M Dt h hP hE hok (.inr (.inr ((alphaOf M Dt h hP hE lay).sig π, i, j))) (FillReach.sig π)
  have hkOut := keyOf_mem M Dt h hP hE hok (.inr (.inl ((alphaOf M Dt h hP hE lay).parent π, i, j))) hs
  rw [hkey] at hkIn
  rw [hkey'] at hkOut
  have hV' : V ∈ (listSlots s lay (3, 0, (lay.pieces.get π).2.1, (evenAug s lay).ocode i, (evenAug s lay).ocode j)).map
      ((evenAug s lay).mat A) := by rw [← hkey]; exact hV
  show _ ∈ FSpan ((listSlots s lay (keyOf M Dt h hP hE (.inr (.inl ((alphaOf M Dt h hP hE lay).parent π, i, j))))).map
    ((evenAug s lay).mat A))
  rw [hkey']
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hV'
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
  have hm' := List.mem_range.mp hm
  have hrow : (evenAug s lay).rows (pslot (lay.pieces.get π)) = sigSz s lay (lay.pieces.get π).2.1 := by
    rw [evenAug_rows_old s lay (hok.slotIdx _ hpm), hok.rows _ hpm]
  have hcol : (evenAug s lay).cols (pslot (lay.pieces.get π)) = parSz lay (lay.pieces.get π).1 := by
    rw [evenAug_cols_old s lay (hok.slotIdx _ hpm), hok.cols _ hpm]
  have hev := Ev.mul (ev_listSlot (A := A) hkIn hm') (ev_slot (o := fOps ((evenAug s lay).mat A))
    (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols) (pslot (lay.pieces.get π))) (by
      rw [hrow]; simp only [colsK, Nat.reduceMod, one_ne_zero, ↓reduceIte])
  have hmem : (bin (slotTok (listSlot s lay (3, 0, (lay.pieces.get π).2.1, (evenAug s lay).ocode i,
      (evenAug s lay).ocode j) m)) (slotTok (pslot (lay.pieces.get π))) 2,
      ((2, (lay.pieces.get π).1 - 1, [], (evenAug s lay).ocode i, (evenAug s lay).ocode j) : Key)) ∈ preIds s lay := by
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hpm, ?_⟩))
    simp only [hps.1, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨(evenAug s lay).ocode i, ocode_mem_names i, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(evenAug s lay).ocode j, ocode_mem_names j,
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, rfl⟩⟩)⟩
  refine mem_fspan_of_preIds A hEx hmem hkOut (hev.congr ?_)
  simp only [Prod.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hcol]; simp only [colsK, Nat.reduceMod, ↓reduceIte, parSz, hps.1]
  · rw [hcol, sig_n M Dt h hP hE hok,
      show ((alphaOf M Dt h hP hE lay).parent π) = decPar lay (lay.pieces.get π).1 from rfl,
      po_n M Dt h hP hE _ (hok.parent _ hpm)]
    erw [hsig]
    simp only [AlphaNum.mcols, Num.prod, hn_n M Dt h hP hE hok, pn_mk, rowsK, Nat.reduceLT, ↓reduceIte,
      Nat.lt_irrefl, EvenLayout.P, fOps, TFof, colsK, Nat.reduceMod, one_ne_zero]

/-- **The flat closure of the lists of an even certificate** (for Theorem 42.1), from the closure identities of
its augmented shape. -/
def flatClosureOf : FlatClosure (numOf M Dt h hP hE lay) (mkOf M Dt h hP hE hok) (tensorOf M Dt h hP hE lay)
    (namesOf M Dt h hP hE) (flatL M Dt h hP hE) where
  TF := TFof M Dt h hP hE
  DF := DFof M Dt h hP hE
  BF := BFof M Dt h hP hE
  hT π := by
    have hpm := List.get_mem lay.pieces π
    refine rep_tensor M Dt h hP hE lay π ((boxed_mat (evenAug s lay) A _).mono ?_ ?_)
    · rw [evenAug_rows_old s lay (hok.slotIdx _ hpm), hok.rows _ hpm, sig_n M Dt h hP hE hok]
      erw [sigCode_sig M Dt h hP hE hok]
    · rw [evenAug_cols_old s lay (hok.slotIdx _ hpm), hok.cols _ hpm,
        show ((alphaOf M Dt h hP hE lay).parent π) = decPar lay (lay.pieces.get π).1 from rfl,
        po_n M Dt h hP hE _ (hok.parent _ hpm)]
  hD := rep_dec M Dt h hP hE lay
  hB := rep_odec M Dt h hP hE lay
  stored := flatL_stored M Dt h hP hE hok
  unit := cl_unit M Dt h hP hE hok hD hS ht hEx
  node := cl_node M Dt h hP hE hok hD hS ht hEx
  old := cl_old M Dt h hP hE hok hD hS ht hEx
  child := cl_child M Dt h hP hE hok hD hS ht hEx
  mark := cl_mark M Dt h hP hE hok hD hS ht hEx
  oldM := cl_oldM M Dt h hP hE hok hD hS ht hEx
  childU := cl_childU M Dt h hP hE hok hD hS ht hEx
  childM := cl_childM M Dt h hP hE hok hD hS ht hEx
  mnode := cl_mnode M Dt h hP hE hok hD hS ht hEx

end SymPlGH.Decision.Even.Cert
