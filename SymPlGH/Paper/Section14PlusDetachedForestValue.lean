module

public import SymPlGH.Paper.Section14PlusDetachedValues

/-!
# The free part of the bent map of several further subtrees (proof of Lemma 14.36, with Lemma 14.43, 'Trees')

For two strings `Y_r`, `Y_t` of further subtrees, the **free part of the forest** (`forestFree`) is the cup of the
colour between the two strings, then the free parts of the bent maps through `Y_r` and through `Y_t`, side by side:
`A^∨ Y_r Y_t A → A^∨ Y_r A A^∨ Y_t A → Y_r Y_t`. By the snake of the colour and the crossing of the colour with a
concatenation (the crossing with `Y_t`, then with `Y_r`), it has the value of the free part of the bent map through
`Y_r Y_t` (`forestFree_value`).

* `bentV_f_cons`: the entries of a bent loop map at an input with its dual colour in front;
* `cupMid_f`: the entries of a map after the cup of a letter inserted between two identities;
* `forestFreeV_eqOn`: the value identity on strings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

variable {d : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The free part of the forest of two strings**: the cup of the colour between the strings, then the free parts of
the bent maps through each string, side by side. -/
def forestFree (s : Bool) (Yr Yt : List (ℕ × Bool)) : CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.colourPort ws s true)) (.tensor (.tensor (Cat.idPorts ws Yr)
      (.tensor (.cup (Cat.colourPort ws s false)) (Cat.idPorts ws Yt))) (.identity (Cat.colourPort ws s false))))
    (.tensor (bentFree Cat ws s Yr) (bentFree Cat ws s Yt))

section Entries

variable {dm : ℕ → ℕ}

/-- **The entries of a bent loop map**, at an input with the dual colour in front: the entry of the loop map at the
output with the colour in front. -/
theorem bentV_f_cons (A : Letter) (L : NVal) (Ys : Word) (hLt : L.tgt = A :: Ys) {y i : List ℕ} {u : ℕ}
    (vy : Valid dm Ys y) (hu : u < dm A.1) :
    (bentV dm (A.1, !A.2) A L Ys).f y (u :: i) = L.f (u :: y) i := by
  obtain ⟨ls, lt, lf⟩ := L
  dsimp only at hLt
  subst hLt
  have hAd : WordNode.dualWord [A] = [(A.1, !A.2)] := rfl
  unfold bentV
  rw [NVal.comp_f_plus dm (by simp [NVal.tensor, NVal.idOn, NVal.capOf, hAd])]
  show sumOver dm ([(A.1, !A.2)] ++ (A :: Ys)) _ = _
  rw [sumOver_app, sumOver_single]
  simp only [sumOver_cons_letter]
  have step : ∀ (a : Fin (dm A.1)) (j : Fin (dm A.1)) (l : List ℕ), Valid dm Ys l →
      ((NVal.capOf [A]).tensor (NVal.idOn Ys)).f y ([(a : ℕ)] ++ (j : ℕ) :: l) *
        ((NVal.idOn [(A.1, !A.2)]).tensor { src := ls, tgt := A :: Ys, f := lf }).f ([(a : ℕ)] ++ (j : ℕ) :: l)
          (u :: i) =
      (if (a : ℕ) = u then 1 else 0) * ((if (j : ℕ) = a then 1 else 0) *
        ((if y = l then 1 else 0) * lf ((j : ℕ) :: l) i)) := by
    intro a j l vl
    simp only [NVal.tensor_f, NVal.capOf, NVal.idOn, List.length_append, List.length_cons, List.length_nil,
      List.length_singleton, hAd]
    simp only [List.take_zero, List.drop_zero, List.singleton_append]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.reverse_singleton,
      List.cons.injEq, and_true, true_and]
    by_cases h1 : (a : ℕ) = u <;> by_cases h2 : (j : ℕ) = a <;> by_cases h3 : y = l <;> simp [h1, h2, h3, eq_comm]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => sumOver_congr dm Ys fun l vl => step a j l vl]
  simp only [sumOver_mul_left, sumOver_delta_l dm Ys y vy]
  rw [Finset.sum_eq_single ⟨u, hu⟩ (fun a _ ha => by
    have : (a : ℕ) ≠ u := fun e => ha (Fin.ext e)
    simp [this]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_eq_single ⟨u, hu⟩ (fun j _ hj => by
    have : (j : ℕ) ≠ u := fun e => hj (Fin.ext e)
    simp [this]) (by simp)]
  simp

/-- **The entries of a map after the cup of a letter between two identities**: the sum over the index of the cup. -/
theorem cupMid_f (A : Letter) (U V : Word) (g : NVal) (hg : g.src = U ++ ([A, (A.1, !A.2)] ++ V)) (o : List ℕ)
    {iu iv : List ℕ} (viu : Valid dm U iu) (viv : Valid dm V iv) :
    (NVal.comp dm ((NVal.idOn U).tensor ((NVal.cupOf [A]).tensor (NVal.idOn V))) g).f o (iu ++ iv) =
      ∑ k : Fin (dm A.1), g.f o (iu ++ ([(k : ℕ), (k : ℕ)] ++ iv)) := by
  have hAd : WordNode.dualWord [A] = [(A.1, !A.2)] := rfl
  have lu := valid_length viu
  have lv := valid_length viv
  rw [NVal.comp_f_plus dm (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hAd, hg])]
  show sumOver dm (U ++ (([A] ++ WordNode.dualWord [A]) ++ V)) _ = _
  rw [hAd, sumOver_app]
  simp only [sumOver_app, sumOver_single, List.singleton_append, sumOver_cons_letter]
  simp only [show ∀ f : List ℕ → ℂ, sumOver dm [] f = f [] from fun _ => rfl, List.nil_append]
  have step : ∀ (m1 : List ℕ), Valid dm U m1 → ∀ (a j : ℕ) (m3 : List ℕ), Valid dm V m3 →
      g.f o (m1 ++ ([a, j] ++ m3)) *
        ((NVal.idOn U).tensor ((NVal.cupOf [A]).tensor (NVal.idOn V))).f (m1 ++ ([a, j] ++ m3)) (iu ++ iv) =
      (if iu = m1 then 1 else 0) * ((if j = a then 1 else 0) * ((if iv = m3 then 1 else 0) *
        g.f o (m1 ++ ([a, a] ++ m3)))) := by
    intro m1 vm1 a j m3 vm3
    have l1 := valid_length vm1
    have l3 := valid_length vm3
    simp only [NVal.tensor_f, NVal.idOn, NVal.cupOf, List.length_append, List.length_cons, List.length_nil,
      List.length_singleton, hAd, List.nil_append]
    rw [List.take_left' (l₁ := m1) (by rw [l1]), List.drop_left' (l₁ := m1) (by rw [l1]),
      List.take_left' (l₁ := iu) (by rw [lu]), List.drop_left' (l₁ := iu) (by rw [lu])]
    simp only [List.take_zero, List.drop_zero, List.cons_append, List.singleton_append, List.take_succ_cons,
      List.drop_succ_cons, List.reverse_singleton, List.cons.injEq, and_true, true_and, List.take_nil,
      List.drop_nil]
    by_cases h1 : iu = m1 <;> by_cases h2 : j = a <;> by_cases h3 : iv = m3 <;>
      simp [h1, h2, h3, eq_comm, List.take_of_length_le, List.drop_of_length_le, lv, l3]
  rw [sumOver_congr dm U fun m1 vm1 => Finset.sum_congr rfl fun (a : Fin (dm A.1)) _ =>
    Finset.sum_congr rfl fun (j : Fin (dm (A.1, !A.2).1)) _ =>
    sumOver_congr dm V fun m3 vm3 => step m1 vm1 (a : ℕ) (j : ℕ) m3 vm3]
  simp only [sumOver_mul_left, sumOver_delta_l dm V iv viv, ← Finset.mul_sum]
  rw [sumOver_delta_l dm U iu viu]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun j _ hj => by
    have : (j : ℕ) ≠ (a : ℕ) := fun e => hj (Fin.ext e)
    simp [this]) (by simp)]
  simp

end Entries


section Forest

variable {Cat ws} {dimE : ℕ → ℕ}

theorem bentFreeV_eq_bentV (s : Bool) (Ys : List Word) :
    bentFreeV Cat dimE s Ys = bentV dimE ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)
      (Cat.colourLetter s false) (Cat.crossLeftV dimE s false Ys) Ys.flatten := by
  unfold bentFreeV bentV
  rw [colourLetter_true_eq Cat s]

variable (Cat dimE) in
/-- **The value of the free part of the forest** of two lists of strings. -/
def forestFreeV (s : Bool) (Rs Ts : List Word) : NVal :=
  NVal.comp dimE ((NVal.idOn [Cat.colourLetter s true]).tensor (((NVal.idOn Rs.flatten).tensor
      ((NVal.cupOf [Cat.colourLetter s false]).tensor (NVal.idOn Ts.flatten))).tensor
        (NVal.idOn [Cat.colourLetter s false])))
    ((bentFreeV Cat dimE s Rs).tensor (bentFreeV Cat dimE s Ts))

/-- **The free part of the forest denotes its value.** -/
theorem cden_forestFree (h : PieceHyps Cat ws dimE) (s : Bool) (Yr Yt : List (ℕ × Bool))
    (hYr : ∀ p ∈ Yr, Cat.PortOK ws p) (hYt : ∀ p ∈ Yt, Cat.PortOK ws p) :
    CDen (Cat.plusProgram ws) (forestFree Cat ws s Yr Yt)
      (forestFreeV Cat dimE s (Yr.map (portWordAt (Cat.plusProgram ws))) (Yt.map (portWordAt (Cat.plusProgram ws)))) := by
  have iAv := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s true)
  rw [word_colourPort] at iAv
  have iA := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s false)
  rw [word_colourPort] at iA
  have uA := cden_cup (pw := Cat.plusProgram ws) h.turns (Cat.colourPort ws s false) (h.dfits (h.port _))
  rw [word_colourPort] at uA
  have iYr := cden_idPorts h Yr
  rw [pws_eq] at iYr
  have iYt := cden_idPorts h Yt
  rw [pws_eq] at iYt
  have lYr : Cat.Listed (Yr.map (portWordAt (Cat.plusProgram ws))).flatten := by rw [← pws_eq]; exact h.pws Yr
  have lYt : Cat.Listed (Yt.map (portWordAt (Cat.plusProgram ws))).flatten := by rw [← pws_eq]; exact h.pws Yt
  refine cden_comp (dimE := dimE) (cden_tensor iAv (cden_tensor (cden_tensor iYr (cden_tensor uA iYt)) iA))
    (cden_tensor (cden_bentFree h s Yr hYr) (cden_bentFree h s Yt hYt)) ?_ (h.dfits ?_)
  · simp [NVal.tensor, NVal.idOn, NVal.cupOf, bentFreeV_src, dualWord_colour (Cat := Cat) s]
  · simp only [NVal.tensor, NVal.idOn, NVal.cupOf, dualWord_colour (Cat := Cat) s, PlusCatalogue.listed_append]
    exact ⟨listed_colour s true, ⟨lYr, ⟨listed_colour s false, listed_colour s true⟩, lYt⟩, listed_colour s false⟩

/-- **The free part of the forest has the value of the free part of the bent map through the concatenation.** -/
theorem forestFreeV_eqOn (s : Bool) (Rs Ts : List Word) :
    NVal.EqOn dimE (forestFreeV Cat dimE s Rs Ts) (bentFreeV Cat dimE s (Rs ++ Ts)) := by
  have hAv : Cat.colourLetter s true = ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) :=
    colourLetter_true_eq Cat s
  have hs : (forestFreeV Cat dimE s Rs Ts).src =
      [Cat.colourLetter s true] ++ ((Rs.flatten ++ Ts.flatten) ++ [Cat.colourLetter s false]) := by
    simp [forestFreeV, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf]
  have ht : (forestFreeV Cat dimE s Rs Ts).tgt = Rs.flatten ++ Ts.flatten := by
    simp [forestFreeV, NVal.comp, NVal.tensor, bentFreeV_tgt]
  refine ⟨by rw [hs, bentFreeV_src]; simp, by rw [ht, bentFreeV_tgt]; simp, fun o i ho hi => ?_⟩
  rw [ht] at ho
  rw [hs] at hi
  obtain ⟨or, ot, rfl, vor, vot⟩ := valid_split dimE ho
  obtain ⟨iu, i', rfl, viu, vi'⟩ := valid_split dimE hi
  obtain ⟨u, r1, hu, h1, rfl⟩ := List.forall₂_cons_left_iff.mp viu
  obtain rfl := List.forall₂_nil_left_iff.mp h1
  obtain ⟨z, ic, rfl, vz, vic⟩ := valid_split dimE vi'
  obtain ⟨zr, zt, rfl, vzr, vzt⟩ := valid_split dimE vz
  obtain ⟨c, r2, hc, h2, rfl⟩ := List.forall₂_cons_left_iff.mp vic
  obtain rfl := List.forall₂_nil_left_iff.mp h2
  rw [hAv] at hu
  -- the first layer as the cup between two identities
  have e1 : NVal.EqOn dimE ((NVal.idOn [Cat.colourLetter s true]).tensor (((NVal.idOn Rs.flatten).tensor
      ((NVal.cupOf [Cat.colourLetter s false]).tensor (NVal.idOn Ts.flatten))).tensor
        (NVal.idOn [Cat.colourLetter s false])))
      ((NVal.idOn ([Cat.colourLetter s true] ++ Rs.flatten)).tensor ((NVal.cupOf [Cat.colourLetter s false]).tensor
        (NVal.idOn (Ts.flatten ++ [Cat.colourLetter s false])))) := by
    rw [NVal.tensor_assoc_eq, NVal.tensor_assoc_eq, ← NVal.tensor_assoc_eq (NVal.idOn _) (NVal.idOn _)]
    exact NVal.EqOn.tensor (tensor_idOn_eqOn _ _) (NVal.EqOn.tensor (NVal.EqOn.refl _) (tensor_idOn_eqOn _ _))
  have e2 := NVal.EqOn.comp e1 (NVal.EqOn.refl ((bentFreeV Cat dimE s Rs).tensor (bentFreeV Cat dimE s Ts)))
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, bentFreeV_src, dualWord_colour (Cat := Cat) s])
  have vo : Valid dimE (forestFreeV Cat dimE s Rs Ts).tgt (or ++ ot) := by
    rw [ht]; exact ho
  have vi : Valid dimE (forestFreeV Cat dimE s Rs Ts).src ([u] ++ ((zr ++ zt) ++ [c])) := by
    rw [hs]; exact hi
  unfold forestFreeV at vo vi
  unfold forestFreeV
  rw [e2.2.2 _ _ vo vi]
  rw [show [u] ++ ((zr ++ zt) ++ [c]) = ([u] ++ zr) ++ (zt ++ [c]) by simp]
  rw [cupMid_f (Cat.colourLetter s false) _ _ _ (by simp [NVal.tensor, bentFreeV_src, hAv]) (or ++ ot)
    (List.rel_append viu vzr)
    (List.rel_append vzt vic)]
  have lr := valid_length vor
  have lzr := valid_length vzr
  have hsplit : ∀ k : ℕ, ([u] ++ zr) ++ ([k, k] ++ (zt ++ [c])) = ([u] ++ (zr ++ [k])) ++ ([k] ++ (zt ++ [c])) := by
    intro k; simp
  have hCt : ∀ Ys : List Word, (Cat.crossLeftV dimE s false Ys).tgt = Cat.colourLetter s false :: Ys.flatten := by
    intro Ys; simp [PlusCatalogue.crossLeftV, crossLeftRevV_tgt]
  simp only [hsplit, NVal.tensor_f, bentFreeV_src, bentFreeV_tgt]
  rw [bentFreeV_eq_bentV (Ys := Rs ++ Ts), show [u] ++ zr ++ (zt ++ [c]) = u :: ((zr ++ zt) ++ [c]) by simp,
    bentV_f_cons _ _ _ (hCt _) (by rw [List.flatten_append]; exact List.rel_append vor vot) hu,
    show u :: (or ++ ot) = [u] ++ (or ++ ot) from rfl, crossLeftV_append_f Cat dimE s false Rs Ts vor vzr vot vzt hc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.take_left' (l₁ := or) lr, List.drop_left' (l₁ := or) lr,
    List.take_left' (l₁ := [u] ++ (zr ++ [(k : ℕ)])) (by simp [lzr]),
    List.drop_left' (l₁ := [u] ++ (zr ++ [(k : ℕ)])) (by simp [lzr])]
  simp only [bentFreeV_eq_bentV, List.singleton_append]
  rw [bentV_f_cons _ _ _ (hCt _) vor hu, bentV_f_cons _ _ _ (hCt _) vot k.isLt]

/-- **The forest identity**: wherever the free part of the forest of `Y_r`, `Y_t` and the free part of the bent map
through `Y_r Y_t` both expand, they go between the same words with the same value in the data `Dt`. -/
theorem forestFree_value (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (s : Bool)
    (hX : X = P.X) (h : PieceHyps Cat ws dimE)
    (hval : ∀ {u v : List (Fin P.R.letters)} (e e' : Expr P.R.signature u v),
      Expr.value P.R.letterDim P.R.signatureMat e = Expr.value P.R.letterDim P.R.signatureMat e' →
        Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat e') :
    ∀ (Yr Yt : List (ℕ × Bool)), (∀ p ∈ Yr ++ Yt, Cat.PortOK ws p) →
      ∀ (u v u' v' : List (Fin P.R.letters)) (E : Expr P.R.signature u v) (E' : Expr P.R.signature u' v')
        (ps ps' : List ℕ),
        CExpr.expandVars X (Cat.plusProgram ws) (forestFree Cat ws s Yr Yt) = some (⟨u, v, E⟩, ps) →
        CExpr.expandVars X (Cat.plusProgram ws) (bentFree Cat ws s (Yr ++ Yt)) = some (⟨u', v', E'⟩, ps') →
          u = u' ∧ v = v' ∧ HEq (Expr.value Dt.dim Dt.mat E) (Expr.value Dt.dim Dt.mat E') := by
  subst hX
  intro Yr Yt hY u v u' v' E E' ps ps' he he'
  have hYr : ∀ p ∈ Yr, Cat.PortOK ws p := fun p hp => hY p (List.mem_append_left _ hp)
  have hYt : ∀ p ∈ Yt, Cat.PortOK ws p := fun p hp => hY p (List.mem_append_right _ hp)
  have c := cden_forestFree h s Yr Yt hYr hYt
  have c' := cden_bentFree h s (Yr ++ Yt) hY
  rw [List.map_append] at c'
  have eV := forestFreeV_eqOn (Cat := Cat) (dimE := dimE) s (Yr.map (portWordAt (Cat.plusProgram ws)))
    (Yt.map (portWordAt (Cat.plusProgram ws)))
  have lY : Cat.Listed ((Yr.map (portWordAt (Cat.plusProgram ws))) ++ (Yt.map (portWordAt (Cat.plusProgram ws)))).flatten := by
    rw [← List.map_append, ← pws_eq]; exact h.pws _
  have fs : DFits dimE P (forestFreeV Cat dimE s (Yr.map (portWordAt (Cat.plusProgram ws)))
      (Yt.map (portWordAt (Cat.plusProgram ws)))).src := by
    rw [eV.1, bentFreeV_src]
    refine h.dfits ?_
    simp only [PlusCatalogue.listed_append]
    exact ⟨listed_colour s true, lY, listed_colour s false⟩
  have ft : DFits dimE P (forestFreeV Cat dimE s (Yr.map (portWordAt (Cat.plusProgram ws)))
      (Yt.map (portWordAt (Cat.plusProgram ws)))).tgt := by
    rw [eV.2.1, bentFreeV_tgt]; exact h.dfits lY
  obtain ⟨hu, hv, hE⟩ := value_heq_of_cden c c' eV fs ft he he'
  subst hu hv
  exact ⟨rfl, rfl, heq_of_eq (hval E E' (eq_of_heq hE))⟩

end Forest

end SymPlGH.Paper.Section14Record
