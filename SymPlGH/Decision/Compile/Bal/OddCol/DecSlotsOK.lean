module

public import SymPlGH.Decision.Compile.Bal.OddCol.DecSlots

@[expose] public section

attribute [local simp] Function.swap

/-!
# The decoding entries have their decoding slots at a completion

Section 44 with Section 43, completeness direction. At a completion whose appended slots
after the slots `pre₀` are the decoding slots (`GradTab.decTl`) of the columns and of the tested word of a layout,
followed by the slots of a graded table whose input letters are the cut letters of its bridges:

* `GradTab.mem_decEntsAt`: every decoding entry at the words of carrier letters, end indices `i`, `k` and inner
  indices `p`, `q` comes from equal irreducible strings, a summand of the source and one of the target with forms
  reading them, and blocks of the encodings of their words;
* `GradTab.pushes_decL`, `GradTab.pushes_decR`: its left and right factors push the values of the slots of the
  factors (`decFacLV`, `decFacRV`), from the readings of the maps around the tested block (`rd_postMap`,
  `rd_preMap`) and the values of the blocks of the encodings (`SkelFacts.ev_blkVal`);
* `GradTab.decSlots_some`: when the identities of the decoding slots (`decIds`) are further identities, every decoding
  entry of the layout has its two decoding slots.
-/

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

section Sizes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} (hz : 𝟙 z = 0) (O : List (BimCat F))
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

local notation "FC" => BalData.flatCat (extData G R D hz O)
local notation "XR" => real (gl (extR G R D z O) (extD G R D z O))

/-- The size of the code list of a word of the shape in the skeleton is the size of the word. -/
theorem csz_canonG_osz (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (X : Word (Bool ⊕ κ)) :
    s₀.csz (s₀.gl' (s₀.canonG ((FC).ol (XR X)))) = (FC).osz (XR X) := by
  have h1 := ol_extGl (G := G) (R := R) (D := D) O hz X
  rw [h1, gl_canonG' _ (gcodes_ne X) fun c hc => by rw [hF.dims]; exact gcodes_le_bimDims G R D X c hc]
  show s₀.csz (gcodes (bimE G R D z) X) = szL (FC).dim ((FC).ol (XR X))
  rw [h1]
  exact (szL_extData_gcodes hz O hF.dims hF.kdim X).symm

end Sizes

section Pushes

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
  {tl₀ : List DSlot} {ex₀ : List (List MTok × List MTok)} {bas : List ℕ}
  (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ ex₀) (A := s₀.extendA A₀ tl₀) bas)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ ms
local notation "Rd" => Reads (BalData.flatCat (extData G R D hz O)) (Shape.mat (SS) (AA)) (Shape.rows (SS))
  (Shape.cols (SS))
local notation "FC" => BalData.flatCat (extData G R D hz O)
local notation "XR" => real (gl (extR G R D z O) (extD G R D z O))
local notation "WR" => real (gl (woR G R D z O) (woD G R D z O))

include hN hF hk hT in
/-- The size of the letter of the bridge at an end index, read by the letter table of the completion. -/
theorem szL_dC (i : T.br.I) :
    szL (ltabOf (SS) (GP)).dimC [dC (GP).brg (T.eI.symm i).val] = (FC).osz (T.br.Db i) := by
  have HB := T.brg_rd hz sc hN ex ms hF hk hT
  rw [HB.tab.szL_dimC (l := [dC (GP).brg (T.eI.symm i).val]) (by simpa using HB.D_good i)]
  show _ = szL (FC).dim ((FC).ol (T.br.Db i))
  rw [HB.D i]

include hN hF hk hT in
/-- The size of a strand followed by the second letter of the bridge at an end index, read by the letter table of
the completion. -/
theorem szL_strand_dPC (x : List (GLetter T.gc.Φ.n)) (k : T.br.I) :
    szL (ltabOf (SS) (GP)).dimC ((strandOf (ltabOf (SS) (GP)) (GP).lets (x.map (FactorsC.cl T.gc.Φ))).1 ++
      [dPC (GP).brg (T.eI.symm k).val]) = (FC).osz ((Spaces.Graded.strS T.gc.ltr x).V ⊗ T.br.Db' k) := by
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HB := T.brg_rd hz sc hN ex ms hF hk hT
  obtain ⟨hv1, -, gv, -, -, -⟩ := H.rd_strand x
  have hl : ∀ c ∈ (strandOf (ltabOf (SS) (GP)) (GP).lets (x.map (FactorsC.cl T.gc.Φ))).1 ++
      [dPC (GP).brg (T.eI.symm k).val], c ≤ nO (SS) (GP) := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · rw [← hv1] at hc
      exact gv.2 c hc
    · rw [List.mem_singleton] at hc
      subst hc
      exact HB.D'_good k
  rw [HB.tab.szL_dimC hl]
  show _ = szL (FC).dim ((FC).ol ((Spaces.Graded.strS T.gc.ltr x).V ⊗ T.br.Db' k))
  rw [FlatCat.ol_tensor, hv1, HB.D' k]

include hN hF hk hT in
/-- **The decoding entries at the words of carrier letters** with end indices `i`, `k` and inner indices `p`, `q`
(Section 44): at equal irreducible strings of the first-rule procedure, a summand `u` of the source and a
summand `v` of the target of the bent normal form with forms reading them, and blocks of the encodings of their words;
the sizes beside the tested block are those of the letter of the bridge at `i` and of the strand followed by the
second letter of the bridge at `k`. -/
theorem mem_decEntsAt {bas' : List ℕ} {ℓ r : ℕ} (lx ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I)
    (p q : List T.br.I) (hp : p.length = (Cut.flatW (rnest lx)).length - 1)
    (hq : q.length = (Cut.flatW (rnest ly)).length - 1) {e : DecE}
    (he : e ∈ decEntsAt (SS) (GP) bas' (lx.map (optCode (carrierCode G R D z)))
      (ly.map (optCode (carrierCode G R D z))) ℓ r (T.eI.symm i).val (T.eI.symm k).val
      (p.map fun j => (T.eI.symm j).val) (q.map fun j => (T.eI.symm j).val)) :
    ∃ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2,
    ∃ u : (T.ansSrc (T.ansPaths h)).ι, ∃ tu : TM,
      Rd tu (((T.srcS (T.ansPaths h) u : ℝ) : ℂ) • (T.ansSrc (T.ansPaths h)).j u) ∧
    ∃ v : (T.ansTgt (T.ansPaths h)).ι, ∃ tv : TM,
      Rd tv (((T.tgtS (T.ansPaths h) v : ℝ) : ℂ) • (T.ansTgt (T.ansPaths h)).j v) ∧
    ∃ pb ∈ encBlocks s₀ bas' ((FC).ol (XR ((T.ansSrc (T.ansPaths h)).P u))),
    ∃ qb ∈ encBlocks s₀ bas' ((FC).ol (XR ((T.ansTgt (T.ansPaths h)).P v))),
    e = (((pb.1, pb.2.1), (qb.1, qb.2.1)), ((FC).osz (T.br.Db i),
        (FC).osz ((Spaces.Graded.strS T.gc.ltr (T.ansPaths h).PM.last).V ⊗ T.br.Db' k)),
      ([(0, ℓ, 0)] ++ (decPost (SS) (GP) (ly.map (optCode (carrierCode G R D z))) (T.eI.symm i).val
          (T.eI.symm k).val (q.map fun j => (T.eI.symm j).val)
          (((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc).map fun e => (T.eZ.symm e).val)
          (pathT (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (codesOf (T.ansPaths h).PL)
            ((nstr T.gc T.inp (inWord T.gc T.inp
              ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ)))
          (strandOf (ltabOf (SS) (GP)) (GP).lets ((T.ansPaths h).PM.last.map (FactorsC.cl T.gc.Φ))) tv).2.2 ++
        [(2, 0, 0)] ++ KT ((FC).osz (T.br.Db i))
          ((FC).osz ((Spaces.Graded.strS T.gc.ltr (T.ansPaths h).PM.last).V ⊗ T.br.Db' k))
          (qb.2.2 ++ [(4, 0, 0)]) ++ [(2, 0, 0)],
        KT ((FC).osz (T.br.Db i)) ((FC).osz ((Spaces.Graded.strS T.gc.ltr (T.ansPaths h).PM.last).V ⊗ T.br.Db' k))
          pb.2.2 ++
          ((decPre (SS) (GP) (lx.map (optCode (carrierCode G R D z))) (T.eI.symm i).val (T.eI.symm k).val
            (p.map fun j => (T.eI.symm j).val)
            (((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc).map fun e => (T.eZ.symm e).val)
            (pathT (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (codesOf (T.ansPaths h).PM)
              ((nstr T.gc T.inp (inWord T.gc T.inp
                ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ)))
            (strandOf (ltabOf (SS) (GP)) (GP).lets ((T.ansPaths h).PM.last.map (FactorsC.cl T.gc.Φ))) tu).2.2 ++
            [(0, r, 0)] ++ [(2, 0, 0)]) ++ [(2, 0, 0)])) := by
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HA := T.let_all hz sc s₀ A₀ hN ex ms
  have HI := T.in_rd hz sc hN ex ms hF hT H
  have HIA := T.in_all hz sc s₀ A₀ hN ex ms
  have HR := T.rule_rd hz sc hN ex ms hF hT H
  have HRA := T.rule_all hz sc s₀ A₀ hN ex ms
  have hlc : ∀ x, carrierCode G R D z x ≠ 0 := by
    rintro (b | e)
    · simp [carrierCode]
    · exact e.elim
  have e1 := T.pathEnts_cutIns hz (N₀ := N₀) ms hci (Cut.flatW (rnest lx)) i k p hp
  have e2 := T.pathEnts_cutIns hz (N₀ := N₀) ms hci (Cut.flatW (rnest ly)) i k q hq
  have ex1 := HI.nstr_inWord ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc)
  have ey1 := HI.nstr_inWord ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc)
  simp only [decEntsAt, fltC_codes hlc, e1, e2, ← ex1, ← ey1] at he
  split_ifs at he with hxy
  · simp only [List.mem_flatMap, List.mem_map] at he
    obtain ⟨tu, htu, tv, htv, pb, hpb, qb, hqb, rfl⟩ := he
    have hPM : codesOf (T.ansPaths hxy).PM = (reducePath (GP).fac _).1 := (T.ansPaths hxy).hPM
    have hPL : codesOf (T.ansPaths hxy).PL = (reducePath (GP).fac _).1 := (T.ansPaths hxy).hPL
    have hPMe : (reducePath (GP).fac _).2 = (T.ansPaths hxy).PM.last.map (FactorsC.cl T.gc.Φ) :=
      (T.ansPaths hxy).hPMe
    rw [← hPM] at htu
    rw [← hPL, hPMe] at htv
    have hA := GradAll.AllRd.pairs H.tab
      (GradAll.allRd_noJ H HA HI HIA ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc))
      (GradAll.RuleAll.allRd_path H HA HR HRA (T.ansPaths hxy).PM)
      (fun _ => H.word.good_real H.tab.unit _) (fun _ => H.word.good_real H.tab.unit _)
    have hB := GradAll.AllRd.pairs H.tab (GradAll.AllRd.pairs H.tab
      (GradAll.allRd_noJ H HA HI HIA ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))
      (GradAll.RuleAll.allRd_path H HA HR HRA (T.ansPaths hxy).PL) (fun _ => H.word.good_real H.tab.unit _)
      (fun _ => H.word.good_real H.tab.unit _)) (GradAll.LetAll.allRd_pvT H HA (T.ansPaths hxy).PM.last)
      (fun _ => H.word.good_real H.tab.unit _) (fun _ => H.word.good_real H.tab.unit _)
    obtain ⟨u, hu⟩ := hA tu htu
    obtain ⟨v, hv⟩ := hB tv htv
    rw [Shape.encBlocks_extend_fillUniv, hu.2.1] at hpb
    rw [Shape.encBlocks_extend_fillUniv, hv.2.1] at hqb
    refine ⟨hxy, u, tu, hu, v, tv, hv, pb, hpb, qb, hqb, ?_⟩
    rw [← hPM, ← hPL, hPMe]
    simp only [T.szL_dC hz sc hN ex ms hF hk hT i,
      T.szL_strand_dPC hz sc hN ex ms hF hk hT (T.ansPaths hxy).PM.last k]
  · exact absurd he List.not_mem_nil

include hN hF hk hT in
/-- **The left factor of a decoding entry pushes the value of its slot** at the completion (the decoded span): the
decoding slot, the form reading the map after the tested block, and the adjoint of the block of the encoding beside
the identities. -/
theorem pushes_decL
    (hb : RowsEnc.BasisOK (s := s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex) (A := AA) bas)
    (ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (q : List T.br.I)
    (hq : q.length = (Cut.flatW (rnest ly)).length - 1) {es : List T.inp.ι}
    (P : T.AnsPaths es ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc)) (v : (T.ansTgt P).ι)
    {tv : TM} (htv : Rd tv (((T.tgtS P v : ℝ) : ℂ) • (T.ansTgt P).j v)) {qb : BlkD}
    (hqb : qb ∈ encBlocks s₀ bas ((FC).ol (XR ((T.ansTgt P).P v)))) {ℓ rℓ : ℕ} {Mℓ : FM}
    (hℓr : (SS).rows ℓ = rℓ) (hℓc : (SS).cols ℓ = (FC).osz (WR (rnest ly))) (hℓm : (SS).mat (AA) ℓ = Mℓ) :
    Pushes ((SS).mat (AA)) (SS).rows (SS).cols
      ([(0, ℓ, 0)] ++ (decPost (SS) (GP) (ly.map (optCode (carrierCode G R D z))) (T.eI.symm i).val
          (T.eI.symm k).val (q.map fun j => (T.eI.symm j).val)
          (((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc).map fun e => (T.eZ.symm e).val)
          (pathT (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (codesOf P.PL)
            ((nstr T.gc T.inp (inWord T.gc T.inp
              ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ)))
          (strandOf (ltabOf (SS) (GP)) (GP).lets (P.PM.last.map (FactorsC.cl T.gc.Φ))) tv).2.2 ++
        [(2, 0, 0)] ++ KT ((FC).osz (T.br.Db i)) ((FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k))
          (qb.2.2 ++ [(4, 0, 0)]) ++ [(2, 0, 0)])
      ((T.decFacL hz hci hF hk hb₀ rℓ Mℓ ly i k q P v qb).1, (T.decFacL hz hci hF hk hb₀ rℓ Mℓ ly i k q P v qb).2.1,
        T.decFacLV hz hci hF hk hb₀ rℓ Mℓ ly i k q P v qb) := by
  have hpost := T.rd_postMap hz sc hN ex ms hF hk hT hci ly i k q hq P v (T.tgtS P v) htv
  have hsrc : szL (FC).dim ((FC).ol (T.br.Db i ⊗ (XR ((T.ansTgt P).P v) ⊗
      ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)))) = (FC).osz (T.br.Db i) *
      ((FC).osz (XR ((T.ansTgt P).P v)) * (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)) := by
    simp only [FlatCat.osz, FlatCat.ol_tensor, szL_append]
  have s1 := Pushes.mul (Pushes.slot (mat := (SS).mat (AA)) (rows := (SS).rows) (cols := (SS).cols) ℓ 0)
    hpost.2.2 hℓc 0 0
  rw [hℓr, hℓc, hℓm, hsrc] at s1
  have hq3 : Pushes ((SS).mat (AA)) (SS).rows (SS).cols qb.2.2 (s₀.csz (blkNl s₀ qb.1 qb.2.1),
      (FC).osz (XR ((T.ansTgt P).P v)), hF.blkVal hk hb₀ ((FC).ol (XR ((T.ansTgt P).P v))) qb) := by
    have h := hF.ev_blkVal hk hb₀ ((FC).ol (XR ((T.ansTgt P).P v))) hqb hb
    rw [csz_canonG_osz hz O hF] at h
    exact h
  exact Pushes.mul s1 (pushes_KT (Pushes.adj hq3 0 0) _ _) rfl 0 0

include hN hF hk hT in
/-- **The right factor of a decoding entry pushes the value of its slot** at the completion (the decoded span): the
block of the encoding beside the identities, the form reading the map before the tested block, and the column. -/
theorem pushes_decR
    (hb : RowsEnc.BasisOK (s := s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex) (A := AA) bas)
    (lx : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (p : List T.br.I)
    (hp : p.length = (Cut.flatW (rnest lx)).length - 1) {es' : List T.inp.ι}
    (P : T.AnsPaths ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc) es') (u : (T.ansSrc P).ι)
    {tu : TM} (htu : Rd tu (((T.srcS P u : ℝ) : ℂ) • (T.ansSrc P).j u)) {pb : BlkD}
    (hpb : pb ∈ encBlocks s₀ bas ((FC).ol (XR ((T.ansSrc P).P u)))) {rr : ℕ} {cv : FM}
    (hrr : (SS).rows rr = (FC).osz (WR (rnest lx))) (hrc : (SS).cols rr = 1) (hrm : (SS).mat (AA) rr = cv) :
    Pushes ((SS).mat (AA)) (SS).rows (SS).cols
      (KT ((FC).osz (T.br.Db i)) ((FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)) pb.2.2 ++
        ((decPre (SS) (GP) (lx.map (optCode (carrierCode G R D z))) (T.eI.symm i).val (T.eI.symm k).val
          (p.map fun j => (T.eI.symm j).val)
          (((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc).map fun e => (T.eZ.symm e).val)
          (pathT (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (codesOf P.PM)
            ((nstr T.gc T.inp (inWord T.gc T.inp
              ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ)))
          (strandOf (ltabOf (SS) (GP)) (GP).lets (P.PM.last.map (FactorsC.cl T.gc.Φ))) tu).2.2 ++
          [(0, rr, 0)] ++ [(2, 0, 0)]) ++ [(2, 0, 0)])
      ((T.decFacR hz hci hF hk hb₀ cv lx i k p P u pb).1, (T.decFacR hz hci hF hk hb₀ cv lx i k p P u pb).2.1,
        T.decFacRV hz hci hF hk hb₀ cv lx i k p P u pb) := by
  have hpre := T.rd_preMap hz sc hN ex ms hF hk hT hci lx i k p hp P u (T.srcS P u) htu
  have htgt : szL (FC).dim ((FC).ol (T.br.Db i ⊗ (XR ((T.ansSrc P).P u) ⊗
      ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)))) = (FC).osz (T.br.Db i) *
      ((FC).osz (XR ((T.ansSrc P).P u)) * (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)) := by
    simp only [FlatCat.osz, FlatCat.ol_tensor, szL_append]
  have s1 := Pushes.mul hpre.2.2 (Pushes.slot (mat := (SS).mat (AA)) (rows := (SS).rows) (cols := (SS).cols) rr 0)
    hrr.symm 0 0
  rw [hrc, hrm] at s1
  simp only [htgt] at s1
  have hp3 : Pushes ((SS).mat (AA)) (SS).rows (SS).cols pb.2.2 (s₀.csz (blkNl s₀ pb.1 pb.2.1),
      (FC).osz (XR ((T.ansSrc P).P u)), hF.blkVal hk hb₀ ((FC).ol (XR ((T.ansSrc P).P u))) pb) := by
    have h := hF.ev_blkVal hk hb₀ ((FC).ol (XR ((T.ansSrc P).P u))) hpb hb
    rw [csz_canonG_osz hz O hF] at h
    exact h
  exact Pushes.mul (pushes_KT hp3 _ _) s1 rfl 0 0

include hN hF hk hT in
/-- **Every decoding entry of a layout has its two decoding slots** at a completion (Section 44) whose
appended slots are the slots `pre₀` and the decoding slots of the columns and of the tested word of the layout, padded
to `N₀`, then the slots of the graded table: when the words of the layout have carrier letters, its decoding slot and
its columns hold `M_ℓ` and `c_v` with the sizes of its words, the completion has the basis columns of the layout, and
the identities of the decoding slots are further identities. -/
theorem decSlots_some
    (hb : RowsEnc.BasisOK (s := s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex) (A := AA) bas)
    {pre₀ : List DSlot} {rℓ : ℕ} {Mℓ : FM} {cv : ℕ → FM} {cols : List (ℕ × List ℕ)} {yw : List ℕ}
    (hpre : pre = pre₀ ++ T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw) {lay : Cols.ColsLayout}
    (hcols : lay.2.1 = cols) (hyw : lay.toRows.2.2.1 = yw) (hbas : lay.1.2.2.2.1 = bas)
    (hcw : ∀ y ∈ cols, ∀ c ∈ y.2, ∃ x, carrierCode G R D z x = c) (hcy : ∀ c ∈ yw, ∃ x, carrierCode G R D z x = c)
    (hℓr : (SS).rows lay.1.2.1 = rℓ) (hℓc : (SS).cols lay.1.2.1 = (FC).osz (WR (rnest (carrierWord G R D z yw))))
    (hℓm : (SS).mat (AA) lay.1.2.1 = Mℓ)
    (hcol : ∀ y ∈ cols, (SS).rows y.1 = (FC).osz (WR (rnest (carrierWord G R D z y.2))) ∧ (SS).cols y.1 = 1 ∧
      (SS).mat (AA) y.1 = cv y.1)
    (hex : ∀ e ∈ decIds (SS) (AA) (GP) lay (s₀.mats.length + pre₀.length)
      (T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw).length, e ∈ ex) :
    ∀ e ∈ decEntsLay (SS) (GP) lay, (decSlot (SS) e.2.2.1).isSome = true ∧ (decSlot (SS) e.2.2.2).isSome = true := by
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
  -- the decoding slots at the completion
  have hsl : (SS).SlotsAt (AA) (s₀.mats.length + pre₀.length) (T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw) := by
    subst hpre
    have h := Shape.slotsAt_extend s₀ A₀ pre₀ (T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw)
      (List.replicate (N₀ - s₀.mats.length - (pre₀ ++ T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw).length)
        DSlot.empty ++ T.gtlOf hz F.k sc) ex
    have e : pre₀ ++ T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw ++
        (List.replicate (N₀ - s₀.mats.length - (pre₀ ++ T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw).length)
          DSlot.empty ++ T.gtlOf hz F.k sc) =
        padSlots s₀.mats.length N₀ (pre₀ ++ T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw) (T.gtlOf hz F.k sc) := by
      simp only [padSlots, List.append_assoc]
    rw [e] at h
    exact h
  intro e he
  have he₀ := he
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
  obtain ⟨h, u, tu, hu, v, tv, hv, pb, hpb, qb, hqb, rfl⟩ :=
    T.mem_decEntsAt hz sc hN ex ms hF hk hT hci _ _ i k pI qI hpl hql he
  rw [hbas] at hpb hqb
  obtain ⟨hrr, hrc, hrm⟩ := hcol y hy
  refine ⟨decSlot_some_of_slot hsl hex he₀ (Or.inl rfl)
    (T.decFacL_mem (hb₀ := hb₀) (rℓ := rℓ) (Mℓ := Mℓ) (cv := cv) hy i k hpl hql h v hqb) rfl
    (T.pushes_decL hz sc hN ex ms hF hk hT hci hb₀ hb _ i k qI hql (T.ansPaths h) v hv hqb hℓr hℓc hℓm),
    decSlot_some_of_slot hsl hex he₀ (Or.inr rfl)
    (T.decFacR_mem (hb₀ := hb₀) (rℓ := rℓ) (Mℓ := Mℓ) (cv := cv) hy i k hpl hql h u hpb) rfl
    (T.pushes_decR hz sc hN ex ms hF hk hT hci hb₀ hb _ i k pI hpl (T.ansPaths h) u hu hpb hrr hrc hrm)⟩

end GradTab

end Pushes

end SymPlGH.Decision.Compile.Bal.OddCol
