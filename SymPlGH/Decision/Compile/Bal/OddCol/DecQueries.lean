module

public import SymPlGH.Decision.Compile.Bal.OddCol.DecSlotsOK
public import SymPlGH.Decision.Compile.Bal.Graded.SumLen

/-!
# The queries of the tested spaces of the decoding entries

Lemma 43.2 (the queries of the tested spaces `H(iU, jV)` are listed) with Section 44,
completeness direction. The tested spaces of a decoding entry are a block of the encoding of the word of a summand of
the source of the bent normal form and a block of the encoding of the word of a summand of its target. When these
summand words have at most `dG` leaves, the queries of the tested space are those of the block tests of a row layout
whose column and tested words are the two summand words, which the skeleton lists (`SkelFacts.queries`), and the
completion keeps the queries of the skeleton (`GradTab.queries_decEntsLay`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

attribute [local instance] Bridges.fin

/-- **The tested spaces of the block tests of a row layout with one column**: every pair of blocks of the encodings
of the word of the column and of the tested word is the tested space of a block test. -/
theorem mem_testsAtFn_one {s : Shape} {bas cs cs' : List ℕ} {pb qb : BlkD} (hpb : pb ∈ encBlocks s bas cs)
    (hqb : qb ∈ encBlocks s bas cs') :
    ∃ t ∈ testsAtFn s (((0, 0, [], (bas, [])), [(0, 0, cs)], cs', [], [], []) : RowsLayout) [],
      t.1 = ((pb.1, pb.2.1), (qb.1, qb.2.1)) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpb
  obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hqb
  refine ⟨((((encBlocks s bas cs)[j].1, (encBlocks s bas cs)[j].2.1),
    ((encBlocks s bas cs')[j'].1, (encBlocks s bas cs')[j'].2.1)), (0 + 1 + j, 0 + 1 + j'), ((1, 1), [])), ?_, rfl⟩
  unfold testsAtFn
  refine List.mem_flatMap.2 ⟨(0, 0, cs), List.mem_singleton_self _, List.mem_flatMap.2 ⟨((encBlocks s bas cs)[j], j),
    List.mem_zipIdx_iff_getElem?.2 (by simp [hj]), List.mem_map.2 ⟨((encBlocks s bas cs')[j'], j'),
      List.mem_zipIdx_iff_getElem?.2 (by simp [hj']), rfl⟩⟩⟩

section Leaves

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs)

/-- **The summands of the source and the target of the bent normal forms** at words of at most `d + 4` input letters
have at most `(d + 4) (2 + redB X) (W + 2)^(X + 2)` leaves, `X = (d + 4) (S + 2)`, when the wraps of the grading
letters, the objects of the rules and the presented objects of the input letters have summands of at most `W` leaves
and the strings of the input letters at most `S` letters (Section 44; this is `ansD0` at `W = oddW k ℓ a`,
`S = inStrLen k ℓ`). -/
theorem wleaves_ans_le {es es' : List T.inp.ι} (P : T.AnsPaths es es') {W S d : ℕ} (hW : 1 ≤ W)
    (hU : ∀ a, LeavesLe W (T.gc.ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe W ((T.gc.ltr a).W.letter l).obj)
    (hB : ∀ r h, LeavesLe W (T.gc.Rs.B r h)) (hA : ∀ z, LeavesLe W (T.inp.A z)) (hv : ∀ z, (T.inp.v z).length ≤ S)
    (hes : es.length ≤ d + 4) (hes' : es'.length ≤ d + 4) :
    (∀ u, wleaves ((T.ansSrc P).P u) ≤
        (d + 4) * (2 + Loops.Cut.redB ((d + 4) * (S + 2))) * (W + 2) ^ ((d + 4) * (S + 2) + 2)) ∧
      ∀ v, wleaves ((T.ansTgt P).P v) ≤
        (d + 4) * (2 + Loops.Cut.redB ((d + 4) * (S + 2))) * (W + 2) ^ ((d + 4) * (S + 2) + 2) := by
  set X := (d + 4) * (S + 2) with hX
  set Q := (W + 2) ^ (X + 2) with hQ
  set rB := Loops.Cut.redB X with hrB
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hpowQ : ∀ e : ℕ, e ≤ X + 2 → W ^ e ≤ Q := fun e he =>
    (Nat.pow_le_pow_left (by omega) e).trans (Nat.pow_le_pow_right (by omega) he)
  -- the strings of the two words of input letters
  have hs : (nstr T.gc T.inp (inWord T.gc T.inp es)).length ≤ S * (d + 4) :=
    (length_nstr_inWord T.gc T.inp hv es).trans (Nat.mul_le_mul_left S hes)
  have hs' : (nstr T.gc T.inp (inWord T.gc T.inp es')).length ≤ S * (d + 4) :=
    (length_nstr_inWord T.gc T.inp hv es').trans (Nat.mul_le_mul_left S hes')
  have hSX : S * (d + 4) + 1 ≤ X + 2 := by rw [hX]; nlinarith
  -- the presented objects of the words of input letters
  have hN : ∀ {es₀ : List T.inp.ι}, es₀.length ≤ d + 4 →
      LeavesLe ((d + 5) * Q) (GradRd.flatNobj T.gc T.inp es₀).obj := fun {es₀} h₀ i => by
    have h := leavesLe_flatNobj T.gc T.inp hW hU hL hA hv es₀ i
    have hp : W ^ (S * es₀.length + 1) ≤ Q := hpowQ _ (le_trans (by nlinarith) hSX)
    calc _ ≤ (es₀.length + 1) * W ^ (S * es₀.length + 1) := h
      _ ≤ (d + 5) * Q := Nat.mul_le_mul (by omega) hp
  -- the objects of the reductions
  have hR : ∀ {w : List (GLetter T.gc.Φ.n)} (Pw : SPath T.gc.Φ w), w.length ≤ S * (d + 4) →
      LeavesLe (rB * Q + 1) (GradRd.flatPath T.gc.Rs Pw).obj := fun {w} Pw hw i => by
    have h := leavesLe_flatPath T.gc.ltr T.gc.Rs hW hU hL hB Pw i
    have h1 : Loops.Cut.pathSteps Pw ≤ rB :=
      (Loops.Cut.pathSteps_le Pw).trans (Loops.Cut.redB_mono (by rw [hX]; nlinarith))
    have h2 : W ^ w.length * W ≤ Q := by
      rw [← pow_succ]; exact hpowQ _ (le_trans (by omega) hSX)
    calc _ ≤ Loops.Cut.pathSteps Pw * (W ^ w.length * W) + 1 := h
      _ ≤ rB * Q + 1 := by gcongr
  have hfin : (d + 5) * Q + (rB * Q + 1) + Q ≤ (d + 4) * (2 + rB) * Q := by
    have e1 : (d + 4) * (2 + rB) * Q = ((d + 5) * Q + rB * Q + Q) + ((d + 2) * Q + (d + 3) * (rB * Q)) := by ring
    rw [e1]
    have : 1 ≤ (d + 2) * Q := le_trans hQ1 (Nat.le_mul_of_pos_left Q (by omega))
    omega
  refine ⟨fun u => ?_, fun v => ?_⟩
  · show wleaves ((GradRd.flatNobj T.gc T.inp es).obj.P u.1) +
        wleaves ((GradRd.flatPath T.gc.Rs P.PM).obj.P u.2) ≤ _
    have h1 := hN hes u.1
    have h2 := hR P.PM hs u.2
    omega
  · show wleaves ((GradRd.flatNobj T.gc T.inp es').obj.P v.1.1) +
        wleaves ((GradRd.flatPath T.gc.Rs P.PL).obj.P v.1.2) +
        wleaves ((GradRd.flatPv T.gc.ltr P.PM.last).obj.P v.2) ≤ _
    have h1 := hN hes' v.1.1
    have h2 := hR P.PL hs' v.1.2
    have h3 := leavesLe_flatPv T.gc.ltr hU hL P.PM.last v.2
    have h4 : W ^ P.PM.last.length ≤ Q :=
      hpowQ _ (le_trans (le_trans (Loops.Cut.length_last_le P.PM) hs) (by omega))
    omega

end GradTab

end Leaves

section Queries

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (sc : List ℂ) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)
  (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) (hci : T.CutIns)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "GP" => GradTab.gpartOf T hz F.k N₀ ms
local notation "FC" => BalData.flatCat (extData G R D hz O)
local notation "XR" => real (gl (extR G R D z O) (extD G R D z O))

include hN hF hk hT in
/-- **The decoding entries have their queries** at the completion (Lemma 43.2 and Section 44): when the words
of the layout have carrier letters and every summand of the source and of the target of the bent normal forms
at equal irreducible strings of the cut paths of the words of the layout has at most `dG` leaves, the queries
of the tested space of every decoding entry are listed. -/
theorem queries_decEntsLay {lay : Cols.ColsLayout} {cols : List (ℕ × List ℕ)} {yw : List ℕ}
    (hcols : lay.2.1 = cols) (hyw : lay.toRows.2.2.1 = yw)
    (hcw : ∀ y ∈ cols, ∀ c ∈ y.2, ∃ x, carrierCode G R D z x = c) (hcy : ∀ c ∈ yw, ∃ x, carrierCode G R D z x = c)
    (hlen : ∀ y ∈ cols, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (carrierWord G R D z y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (carrierWord G R D z yw))).length - 1 →
      ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z y.2))) i k p).map hci.ιc))).map
          (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z yw))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2,
      (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ prm.2.2.2.1) ∧
        ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ prm.2.2.2.1) :
    ∀ e ∈ decEntsLay (SS) (GP) lay, queriesPresent (SS) e.1 = true := by
  have hO := T.nO_gpart hz sc s₀ hN ex ms (by rw [hF.dims])
  have hnb : (GP).brg.length = T.nI := T.length_brg_gpartOf hz F.k N₀ ms
  have hlc : ∀ x, carrierCode G R D z x ≠ 0 := by
    rintro (b | e)
    · simp [carrierCode]
    · exact e.elim
  have hcc : ∀ x, carrierCode G R D z x ≤ nO (SS) (GP) := by
    rintro (b | e)
    · rw [hO]
      have h1 := hT.two
      have h2 := Bool.toNat_le b
      simp only [carrierCode]
      omega
    · exact e.elim
  intro e he
  unfold decEntsLay at he
  rw [hcols] at he
  obtain ⟨y, hy, he⟩ := List.mem_flatMap.1 he
  have hla : gclO (SS) (GP) y.2 = (carrierWord G R D z y.2).map (optCode (carrierCode G R D z)) := by
    rw [carrierWord_codes (hcw y hy)]
    exact gclO_olc fun c hc => by obtain ⟨x, rfl⟩ := hcw y hy c hc; exact hcc x
  have hlY : gclO (SS) (GP) lay.toRows.2.2.1 = (carrierWord G R D z yw).map (optCode (carrierCode G R D z)) := by
    rw [hyw, carrierWord_codes hcy]
    exact gclO_olc fun c hc => by obtain ⟨x, rfl⟩ := hcy c hc; exact hcc x
  simp only [decEnts, hla, hlY, hnb, fltC_codes hlc, List.length_map, List.mem_flatMap, List.mem_range] at he
  obtain ⟨i₀, hi, k₀, hk₀, p, hp, q, hq, he⟩ := he
  obtain ⟨pI, hpl, rfl⟩ := GradRd.exists_idxList T.eI hp
  obtain ⟨qI, hql, rfl⟩ := GradRd.exists_idxList T.eI hq
  rw [← T.eI_symm_val hi, ← T.eI_symm_val hk₀] at he
  generalize T.eI ⟨i₀, hi⟩ = i at he
  generalize T.eI ⟨k₀, hk₀⟩ = k at he
  obtain ⟨h, u, -, hu, v, -, hv, pb, hpb, qb, hqb, rfl⟩ :=
    T.mem_decEntsAt hz sc hN ex ms hF hk hT hci _ _ i k pI qI hpl hql he
  obtain ⟨hsrc, htgt⟩ := hlen y hy i k pI qI hpl hql h
  obtain ⟨t, ht, ht1⟩ := mem_testsAtFn_one hpb hqb
  rw [queriesPresent_extend_fillUniv, ← ht1]
  refine hF.queries _ (fun y' hy' => ?_) ?_ t ht
  · rw [List.mem_singleton] at hy'
    subst hy'
    show ((FC).ol (XR ((T.ansSrc (T.ansPaths h)).P u))).length ≤ prm.2.2.2.1
    rw [ol_extGl (G := G) (R := R) (D := D) O hz, gcodes, List.length_map, ← wleaves_eq_length]
    exact hsrc u
  · show ((FC).ol (XR ((T.ansTgt (T.ansPaths h)).P v))).length ≤ prm.2.2.2.1
    rw [ol_extGl (G := G) (R := R) (D := D) O hz, gcodes, List.length_map, ← wleaves_eq_length]
    exact htgt v

end GradTab

end Queries

end SymPlGH.Decision.Compile.Bal.OddCol
