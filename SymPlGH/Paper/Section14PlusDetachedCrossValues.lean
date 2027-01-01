module

public import SymPlGH.Paper.Section14PlusDetachedForestValue

/-!
# The free parts of the bent map of a crossing (proof of Lemma 14.36, with Lemma 14.43, 'Trees')

The free part of the bent map through a string `Y Y_c Y^∨` of a crossing splits at the string: the dual colour passing
`Y` from its left (the crossing of the colour bent at the dual colour, `bendColV`), the identity of `Y_c` and the loop
passing `Y^∨` from its right, then the free part of the bent map through `Y_c` between `Y` and `Y^∨`
(`afterSplitV_eqOn`). The crossings of the colour with the concatenation are the crossings with its parts, one after
the other (`crossLeftV_append_f`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

variable {d : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (dimE : ℕ → ℕ)

/-- **The value of the free part of a bent map split at a string** `Y Y_c Y^∨`: the dual colour passing `Y` from its
left, the identity of `Y_c`, the loop passing `Y^∨` from its right; then the free part through `Y_c` between `Y` and
`Y^∨`. -/
def afterSplitV (s : Bool) (Yw : Word) (Ycs : List Word) (Ydw : Word) : NVal :=
  NVal.comp dimE (NVal.tensor (bendColV dimE (Cat.crossLeftV dimE s false [Yw]) Yw (Cat.colourLetter s false))
      (NVal.tensor (NVal.idOn Ycs.flatten) (Cat.crossLeftV dimE s false [Ydw])))
    (NVal.tensor (NVal.idOn Yw) (NVal.tensor (bentFreeV Cat dimE s Ycs) (NVal.idOn Ydw)))

variable {Cat ws dimE}

theorem crossLeftV_src' (s : Bool) (Ys : List Word) :
    (Cat.crossLeftV dimE s false Ys).src = Ys.flatten ++ [Cat.colourLetter s false] := by
  simp [PlusCatalogue.crossLeftV, crossLeftRevV_src]

theorem crossLeftV_tgt' (s : Bool) (Ys : List Word) :
    (Cat.crossLeftV dimE s false Ys).tgt = Cat.colourLetter s false :: Ys.flatten := by
  simp [PlusCatalogue.crossLeftV, crossLeftRevV_tgt]

/-- **The free part of a bent map through `Y Y_c Y^∨` is its split at the string.** -/
theorem afterSplitV_eqOn (s : Bool) (Yw : Word) (Ycs : List Word) (Ydw : Word) :
    NVal.EqOn dimE (afterSplitV Cat dimE s Yw Ycs Ydw) (bentFreeV Cat dimE s ([Yw] ++ (Ycs ++ [Ydw]))) := by
  have hAv : Cat.colourLetter s true = ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) :=
    colourLetter_true_eq Cat s
  have hs : (afterSplitV Cat dimE s Yw Ycs Ydw).src =
      ([((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)] ++ Yw) ++
        (Ycs.flatten ++ (Ydw ++ [Cat.colourLetter s false])) := by
    simp [afterSplitV, NVal.comp, NVal.tensor, NVal.idOn, bendColV_src, crossLeftV_src']
  have ht : (afterSplitV Cat dimE s Yw Ycs Ydw).tgt = Yw ++ (Ycs.flatten ++ Ydw) := by
    simp [afterSplitV, NVal.comp, NVal.tensor, NVal.idOn, bentFreeV_tgt]
  refine ⟨by rw [hs, bentFreeV_src, hAv]; simp, by rw [ht, bentFreeV_tgt]; simp, fun o i ho hi => ?_⟩
  rw [ht] at ho
  rw [hs] at hi
  obtain ⟨oy, o2, rfl, voy, vo2⟩ := valid_split dimE ho
  obtain ⟨oc, od, rfl, voc, vod⟩ := valid_split dimE vo2
  obtain ⟨i1, i2, rfl, vi1, vi2⟩ := valid_split dimE hi
  obtain ⟨iu, iy, rfl, viu, viy⟩ := valid_split dimE vi1
  obtain ⟨u, r1, hu, h1, rfl⟩ := List.forall₂_cons_left_iff.mp viu
  obtain rfl := List.forall₂_nil_left_iff.mp h1
  obtain ⟨ic, i3, rfl, vic, vi3⟩ := valid_split dimE vi2
  obtain ⟨id, ie, rfl, vid, vie⟩ := valid_split dimE vi3
  obtain ⟨c, r2, hc, h2, rfl⟩ := List.forall₂_cons_left_iff.mp vie
  obtain rfl := List.forall₂_nil_left_iff.mp h2
  have loy := valid_length voy
  have loc := valid_length voc
  have liy := valid_length viy
  have lic := valid_length vic
  -- the right side
  rw [bentFreeV_eq_bentV, show ([u] ++ iy) ++ (ic ++ (id ++ [c])) = u :: ((iy ++ (ic ++ id)) ++ [c]) by simp,
    bentV_f_cons _ _ _ (crossLeftV_tgt' _ _) (by simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append]; exact List.rel_append voy (List.rel_append voc vod)) hu,
    show u :: (oy ++ (oc ++ od)) = [u] ++ (oy ++ (oc ++ od)) from rfl,
    crossLeftV_append_f Cat dimE s false [Yw] (Ycs ++ [Ydw]) (by simpa using voy) (by simpa using viy)
      (by simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append]; exact List.rel_append voc vod) (by simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append]; exact List.rel_append vic vid) hc]
  simp only [crossLeftV_append_f Cat dimE s false Ycs [Ydw] voc vic (by simpa using vod) (by simpa using vid) hc,
    Finset.mul_sum]
  -- the left side
  unfold afterSplitV
  rw [NVal.comp_f_plus dimE (by simp [NVal.tensor, NVal.idOn, bendColV_tgt, crossLeftV_tgt', bentFreeV_src, hAv])]
  rw [show (NVal.tensor (bendColV dimE (Cat.crossLeftV dimE s false [Yw]) Yw (Cat.colourLetter s false))
      (NVal.tensor (NVal.idOn Ycs.flatten) (Cat.crossLeftV dimE s false [Ydw]))).tgt =
      Yw ++ ([((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)] ++
        (Ycs.flatten ++ ([Cat.colourLetter s false] ++ Ydw))) by
    simp [NVal.tensor, NVal.idOn, bendColV_tgt, crossLeftV_tgt']]
  simp only [sumOver_app, sumOver_single]
  have step : ∀ (my : List ℕ), Valid dimE Yw my → ∀ (a : ℕ) (mc : List ℕ), Valid dimE Ycs.flatten mc →
      ∀ (b : ℕ) (md : List ℕ), Valid dimE Ydw md →
      ((NVal.idOn Yw).tensor ((bentFreeV Cat dimE s Ycs).tensor (NVal.idOn Ydw))).f (oy ++ (oc ++ od))
          (my ++ ([a] ++ (mc ++ ([b] ++ md)))) *
        ((bendColV dimE (Cat.crossLeftV dimE s false [Yw]) Yw (Cat.colourLetter s false)).tensor
          ((NVal.idOn Ycs.flatten).tensor (Cat.crossLeftV dimE s false [Ydw]))).f
          (my ++ ([a] ++ (mc ++ ([b] ++ md)))) (u :: (iy ++ (ic ++ id) ++ [c])) =
      (if oy = my then 1 else 0) * ((if ic = mc then 1 else 0) * ((if od = md then 1 else 0) *
        ((bentFreeV Cat dimE s Ycs).f oc (a :: (mc ++ [b])) *
          ((bendColV dimE (Cat.crossLeftV dimE s false [Yw]) Yw (Cat.colourLetter s false)).f (my ++ [a]) (u :: iy) *
            (Cat.crossLeftV dimE s false [Ydw]).f (b :: md) (id ++ [c]))))) := by
    intro my vmy a mc vmc b md vmd
    have lmy := valid_length vmy
    have lmc := valid_length vmc
    have lmd := valid_length vmd
    have lod := valid_length vod
    simp only [NVal.tensor_f, NVal.idOn, bendColV_tgt, bendColV_src, crossLeftV_src', crossLeftV_tgt',
      bentFreeV_src, bentFreeV_tgt, List.length_append, List.length_cons, List.length_singleton, List.length_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    have tk1 : ∀ (n x : ℕ) (l : List ℕ), List.take (1 + n) (x :: l) = x :: List.take n l := by
      intro n x l; rw [Nat.add_comm]; rfl
    have dp1 : ∀ (n x : ℕ) (l : List ℕ), List.drop (1 + n) (x :: l) = List.drop n l := by
      intro n x l; rw [Nat.add_comm]; rfl
    have hS : Ycs.flatten.length = (List.map List.length Ycs).sum := by simp [List.length_flatten]
    rw [hS] at lmc lic loc
    simp [List.take_append, List.drop_append, lmy, lmc, lmd, loy, loc, lod, liy, lic, List.take_of_length_le,
      List.drop_of_length_le]
    simp only [Nat.add_assoc, tk1, dp1]
    simp [List.take_append, List.drop_append, lmy, lmc, lmd, loy, loc, lod, liy, lic, List.take_of_length_le,
      List.drop_of_length_le]
    simp only [@eq_comm _ mc ic]
    by_cases h1 : ic = mc <;> by_cases h2 : od = md <;> by_cases h3 : oy = my <;> simp [h1, h2, h3, eq_comm]
  rw [sumOver_congr dimE Yw fun my vmy => Finset.sum_congr rfl
    fun (a : Fin (dimE ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2).1)) _ =>
    sumOver_congr dimE _ fun mc vmc => Finset.sum_congr rfl fun (b : Fin (dimE (Cat.colourLetter s false).1)) _ =>
    sumOver_congr dimE Ydw fun md vmd => step my vmy a mc vmc b md vmd]
  simp only [sumOver_mul_left, ← Finset.mul_sum, sumOver_delta_l dimE Ydw od vod,
    sumOver_delta_l dimE Ycs.flatten ic vic, sumOver_delta_l dimE Yw oy voy]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bendColV_f dimE (Cat.crossLeftV dimE s false [Yw]) Yw (Cat.colourLetter s false) (by simp [crossLeftV_src']) (by simp [crossLeftV_tgt']) hu a.isLt viy voy,
    bentFreeV_eq_bentV, bentV_f_cons _ _ _ (crossLeftV_tgt' _ _) voc a.isLt]
  simp only [List.singleton_append]
  ring

/-- **The split free part of a bent map denotes its value**: the dual colour passing the port `Y` from its left, the
identities of `Y_c`, the loop passing `Y_d` from its right; then the free part through `Y_c` between `Y` and `Y_d`. -/
theorem cden_afterSplitBody (h : PieceHyps Cat ws dimE) (s : Bool) {Y Yd : ℕ × Bool} {Yc : List (ℕ × Bool)}
    (hY : Cat.PortOK ws Y) (hYd : Cat.PortOK ws Yd) (hYc : ∀ q ∈ Yc, Cat.PortOK ws q) :
    CDen (Cat.plusProgram ws)
      (.comp (.tensor (crossDualExpr Cat ws s [Y]) (.tensor (Cat.idPorts ws Yc) (Cat.crossLeft ws s false [Yd])))
        (.tensor (.identity Y) (.tensor (bentFree Cat ws s Yc) (.identity Yd))))
      (afterSplitV Cat dimE s (portWordAt (Cat.plusProgram ws) Y) (Yc.map (portWordAt (Cat.plusProgram ws)))
        (portWordAt (Cat.plusProgram ws) Yd)) := by
  have hAv := colourLetter_true_eq Cat s
  have cD := (pieceDen_crossDual (dimE := dimE) h s hY).1
  have iYc := cden_idPorts h Yc
  rw [pws_eq] at iYc
  have cLd := cden_crossLeft h s [Yd] (by simpa using hYd)
  simp only [List.map_cons, List.map_nil] at cLd
  have iY := cden_identity (P := P) (pw := Cat.plusProgram ws) Y
  have iYd := cden_identity (P := P) (pw := Cat.plusProgram ws) Yd
  have lYc : Cat.Listed (Yc.map (portWordAt (Cat.plusProgram ws))).flatten := by rw [← pws_eq]; exact h.pws Yc
  have lAv : Cat.Listed [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)] := by
    rw [← hAv]; exact listed_colour s true
  refine cden_comp (dimE := dimE) (cden_tensor cD (cden_tensor iYc cLd))
    (cden_tensor iY (cden_tensor (cden_bentFree h s Yc hYc) iYd)) ?_ (h.dfits ?_)
  · simp [NVal.tensor, NVal.idOn, bendColV_tgt, crossLeftV_tgt', bentFreeV_src, hAv]
  · simp only [NVal.tensor, NVal.idOn, bendColV_tgt, crossLeftV_tgt', PlusCatalogue.listed_append]
    exact ⟨⟨h.port Y, lAv⟩, lYc, listed_cons_mk (Cat.colourLetter_mem s false) (by simpa using h.port Yd)⟩

/-- **The free part of the bent map through `Y Y_c Y_d` splits at the string**: wherever it expands, the split part
expands between the same words with the same value in the data `Dt`. -/
theorem afterSplitBody_value (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (s : Bool)
    (hX : X = P.X) (h : PieceHyps Cat ws dimE)
    (hval : ∀ {u v : List (Fin P.R.letters)} (e e' : Expr P.R.signature u v),
      Expr.value P.R.letterDim P.R.signatureMat e = Expr.value P.R.letterDim P.R.signatureMat e' →
        Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat e')
    {Y Yd : ℕ × Bool} {Yc : List (ℕ × Bool)} (hY : Cat.PortOK ws Y) (hYd : Cat.PortOK ws Yd)
    (hYc : ∀ q ∈ Yc, Cat.PortOK ws q) :
    ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) (bentFree Cat ws s (Y :: (Yc ++ [Yd]))) = some (⟨u, v, e⟩, ps) →
        ∃ (e' : Expr P.R.signature u v) (ps' : List ℕ),
          CExpr.expandVars X (Cat.plusProgram ws)
              (.comp (.tensor (crossDualExpr Cat ws s [Y]) (.tensor (Cat.idPorts ws Yc) (Cat.crossLeft ws s false [Yd])))
                (.tensor (.identity Y) (.tensor (bentFree Cat ws s Yc) (.identity Yd)))) = some (⟨u, v, e'⟩, ps') ∧
            Expr.value Dt.dim Dt.mat e' = Expr.value Dt.dim Dt.mat e := by
  subst hX
  intro u v e ps he
  have hall : ∀ q ∈ Y :: (Yc ++ [Yd]), Cat.PortOK ws q := by
    intro q hq
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | hq | rfl
    · exact hY
    · exact hYc q hq
    · exact hYd
  have c' := cden_bentFree h s (Y :: (Yc ++ [Yd])) hall
  have c := cden_afterSplitBody (dimE := dimE) h s hY hYd hYc
  have eV := afterSplitV_eqOn (Cat := Cat) (dimE := dimE) s (portWordAt (Cat.plusProgram ws) Y)
    (Yc.map (portWordAt (Cat.plusProgram ws))) (portWordAt (Cat.plusProgram ws) Yd)
  have hm : (Y :: (Yc ++ [Yd])).map (portWordAt (Cat.plusProgram ws)) =
      [portWordAt (Cat.plusProgram ws) Y] ++ (Yc.map (portWordAt (Cat.plusProgram ws)) ++
        [portWordAt (Cat.plusProgram ws) Yd]) := by simp
  rw [hm] at c'
  have lY : Cat.Listed ([portWordAt (Cat.plusProgram ws) Y] ++ (Yc.map (portWordAt (Cat.plusProgram ws)) ++
      [portWordAt (Cat.plusProgram ws) Yd])).flatten := by
    rw [← hm, ← pws_eq]; exact h.pws _
  have fs : DFits dimE P (afterSplitV Cat dimE s (portWordAt (Cat.plusProgram ws) Y)
      (Yc.map (portWordAt (Cat.plusProgram ws))) (portWordAt (Cat.plusProgram ws) Yd)).src := by
    rw [eV.1, bentFreeV_src]
    refine h.dfits ?_
    simp only [PlusCatalogue.listed_append]
    exact ⟨listed_colour s true, lY, listed_colour s false⟩
  have ft : DFits dimE P (afterSplitV Cat dimE s (portWordAt (Cat.plusProgram ws) Y)
      (Yc.map (portWordAt (Cat.plusProgram ws))) (portWordAt (Cat.plusProgram ws) Yd)).tgt := by
    rw [eV.2.1, bentFreeV_tgt]; exact h.dfits lY
  obtain ⟨E₀, ps₀, h₀, -⟩ := c
  obtain ⟨hu, hv, hE⟩ := value_heq_of_cden c' (cden_afterSplitBody (dimE := dimE) h s hY hYd hYc) eV.symm
    (by rw [← eV.1]; exact fs) (by rw [← eV.2.1]; exact ft) he h₀
  subst hu hv
  exact ⟨E₀, ps₀, h₀, (hval e E₀ (eq_of_heq hE)).symm⟩

end SymPlGH.Paper.Section14Record
