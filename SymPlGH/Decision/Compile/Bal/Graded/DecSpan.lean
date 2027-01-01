module

public import SymPlGH.Decision.Compile.Bal.Graded.DecForms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The decoded values of the original maps lie in the span of the tested values

See Section 44.

At a map of `T` placed between two maps read by forms and whiskered on both sides, the decoded value lies in the span
of any set containing the decoded values of the decoding entries with these forms (`whisk_mem`): the outer factors
absorb the readings of the two maps, the whiskering gives identities beside the map (`sandwich_whisker`), and the
blocks of the encodings of its words give the tested spaces (`kron_span`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC
open RowsRd RowsTok RowsEnc

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {g : GPart}

local notation "Rd" => Reads M.r (s.mat A) s.rows s.cols
local notation "VV" => ltabOf s g
local notation "Gw" => real (gl M.R M.D)

/-- The size of a tensor of objects is the product of the sizes. -/
theorem osz_tensor (X Y : M.C) : M.r.osz (X ⊗ Y) = M.r.osz X * M.r.osz Y := by
  simp only [FlatCat.osz, M.r.ol_tensor, szL_append]

/-- The size of the normal word at a remainder and a symmetric word is the size of its code list. -/
theorem osz_normal (i : Option s.Rem) (U : Word s.Sym) :
    M.r.osz (normal M.R M.D i U) = s.csz (s.rl i ++ s.sl U) := by
  show szL M.r.dim (M.r.ol _) = _
  rw [M.ol_normal, csz_eq M _ (Shape.inner_append.2 ⟨Shape.inner_rl _, Shape.inner_sl _⟩)]

/-- A program pushing a matrix with given sizes also pushes it with equal sizes. -/
theorem pushes_sizes {mat : ℕ → FM} {rows cols : ℕ → ℕ} {ts : List MTok} {r c r' c' : ℕ} {F : FM}
    (h : Pushes mat rows cols ts (r, c, F)) (hr : r = r') (hc : c = c') : Pushes mat rows cols ts (r', c', F) := by
  subst hr hc; exact h

/-- **A decoded value at a whiskered map of `T` between two maps read by forms** (Lemmas 43.1 and 43.2): it lies in
the span of any set containing the decoded values of the entries with these forms at the blocks of the encodings
of the two words of the map. -/
theorem whisk_mem (hD : Dt.Matches) (hck : M.ListedChecksAt Dt) (hok : s.SymShapeOK) (hJ : M.JointFibres Dt)
    (hu : s.univB = true) (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas) (hA : ActAll s)
    (hns : s.nsym ≤ s.dims.length) (E : List DecE) (S : Set FM) (ℓ r : ℕ)
    (hqp : ∀ e ∈ E, queriesPresent s e.1 = true)
    (hdec : ∀ e ∈ E, ∀ N R : FM,
      Pushes (s.mat A) s.rows s.cols e.2.2.1 (s.rows ℓ, e.2.1.1 * (decRV s e * e.2.1.2), N) →
      Pushes (s.mat A) s.rows s.cols e.2.2.2 (e.2.1.1 * (decRU s e * e.2.1.2), s.cols r, R) →
      ∀ h ∈ M.hterms (s.odec e.1.1.1) (s.odec e.1.2.1) (s.canonS e.1.1.2) (s.canonS e.1.2.2),
        decVal s e (s.rows ℓ) (s.cols r) N R (M.r.read h) ∈ S)
    {W0 W1 Di Zr : M.C} {P' Q' : Word (s.Sym ⊕ s.Rem)} (lu lv : List ℕ) (hP' : s.canonG lu = P')
    (hQ' : s.canonG lv = Q') {tPre tPost : TM} {pre : W0 ⟶ Di ⊗ (Gw P' ⊗ Zr)} {post : Di ⊗ (Gw Q' ⊗ Zr) ⟶ W1}
    (hpre : Rd tPre pre) (hpost : Rd tPost post) (m n : ℕ) (hm : m = M.r.osz Di) (hn : n = M.r.osz Zr)
    (hℓ : s.cols ℓ = M.r.osz W1) (hr : s.rows r = M.r.osz W0)
    (hE : ∀ pb ∈ encBlocks s bas lu, ∀ qb ∈ encBlocks s bas lv,
      (((pb.1, pb.2.1), (qb.1, qb.2.1)), (m, n), ([(0, ℓ, 0)] ++ tPost.2.2 ++ [(2, 0, 0)] ++
        KT m n (qb.2.2 ++ [(4, 0, 0)]) ++ [(2, 0, 0)], KT m n pb.2.2 ++ (tPre.2.2 ++ [(0, r, 0)] ++ [(2, 0, 0)]) ++
          [(2, 0, 0)])) ∈ E)
    {gm : Gw P' ⟶ Gw Q'} (hg : Generated M.d Dt.G gm) :
    RowsRd.sandwich (M := M) (s.rows ℓ) (M.r.osz W1) (s.cols r) (M.r.osz W0) (s.mat A ℓ) (s.mat A r) _ _
      (pre ≫ Di ◁ (gm ▷ Zr) ≫ post) ∈ Submodule.span ℂ S := by
  subst hP' hQ'
  have hS := hck.slots
  rw [sandwich_comp, sandwich_whisker, ← hm, ← hn]
  have hPR := encodings_rd (M := M) (Dt := Dt) hk hb hA hns hD hS lu
  have hQR := encodings_rd (M := M) (Dt := Dt) hk hb hA hns hD hS lv
  refine kron_span hS hD (encodings_isometry hck.unitary hck.isometric _)
    (encodings_isometry hck.unitary hck.isometric _) ?_ (s.rows ℓ) (s.cols r) m n _ _ S ?_
    (Model.generated_mem_Hfam_of_listed hD hck hg)
  · intro p hp q hq
    obtain ⟨bp, hbp, hp1, hp2, -⟩ := exists_of_forall₂ hPR p hp
    obtain ⟨bq, hbq, hq1, hq2, -⟩ := exists_of_forall₂ hQR q hq
    have he := hE bp hbp bq hbq
    obtain ⟨i₀, U₀, pm⟩ := p
    obtain ⟨j₀, V₀, qm⟩ := q
    dsimp only at hp1 hp2 hq1 hq2 ⊢
    subst hp1 hp2 hq1 hq2
    exact RowsRd.spansH_of_queries hD hS hok hJ hu (hqp _ he)
  · intro p hp q hq h hh
    obtain ⟨bp, hbp, hp1, hp2, hp3⟩ := exists_of_forall₂ hPR p hp
    obtain ⟨bq, hbq, hq1, hq2, hq3⟩ := exists_of_forall₂ hQR q hq
    have he := hE bp hbp bq hbq
    obtain ⟨i₀, U₀, pm⟩ := p
    obtain ⟨j₀, V₀, qm⟩ := q
    dsimp only at hp1 hp2 hp3 hq1 hq2 hq3
    subst hp1 hp2 hq1 hq2
    dsimp only at h hh ⊢
    -- the sizes of the tested words and of the whiskered words
    have eP := osz_normal (M := M) (s.odec bp.1) (s.canonS bp.2.1)
    have eQ := osz_normal (M := M) (s.odec bq.1) (s.canonS bq.2.1)
    have eSrc : M.r.osz (Di ⊗ (Gw (s.canonG lu) ⊗ Zr)) = m * (M.r.osz (Gw (s.canonG lu)) * n) := by
      rw [osz_tensor, osz_tensor, hm, hn]
    have eTgt : M.r.osz (Di ⊗ (Gw (s.canonG lv) ⊗ Zr)) = m * (M.r.osz (Gw (s.canonG lv)) * n) := by
      rw [osz_tensor, osz_tensor, hm, hn]
    -- the left factor
    have hpo : Pushes (s.mat A) s.rows s.cols tPost.2.2
        (M.r.osz W1, M.r.osz (Di ⊗ (Gw (s.canonG lv) ⊗ Zr)), M.r.read post) := hpost.2.2
    have hN1 := Pushes.mul (Pushes.slot (mat := s.mat A) (rows := s.rows) (cols := s.cols) ℓ 0) hpo hℓ 0 0
    rw [hℓ] at hN1
    have hq4 : Pushes (s.mat A) s.rows s.cols (bq.2.2 ++ [(4, 0, 0)])
        (M.r.osz (Gw (s.canonG lv)), M.r.osz (normal M.R M.D (s.odec bq.1) (s.canonS bq.2.1)),
          M.r.read (M.d.adjoint qm)) := by
      rw [M.r.read_adjoint]
      exact Pushes.adj hq3 0 0
    have hN := Pushes.mul (pushes_sizes hN1 rfl eTgt) (pushes_KT hq4 m n) rfl 0 0
    -- the right factor
    have hpr : Pushes (s.mat A) s.rows s.cols tPre.2.2
        (M.r.osz (Di ⊗ (Gw (s.canonG lu) ⊗ Zr)), M.r.osz W0, M.r.read pre) := hpre.2.2
    have hR1 := Pushes.mul hpr (Pushes.slot (mat := s.mat A) (rows := s.rows) (cols := s.cols) r 0) hr.symm 0 0
    have hR := Pushes.mul (pushes_KT hp3 m n) (pushes_sizes hR1 eSrc rfl) rfl 0 0
    have key := hdec _ he _ _ (pushes_sizes hN rfl (by rw [eQ]; rfl)) (pushes_sizes hR (by rw [eP]; rfl) rfl) h hh
    unfold decVal decRU decRV at key
    rw [sandK_apply, eP, eQ]
    exact key

/-! ### The blocks of the original maps -/

section Decode

variable (Z : BrAll M Dt g) (HA : ∀ a ∈ g.ans, AnsH M g a) (hO : OverlapTests Z.rules)
  (hne : g.brg ≠ []) (hC : brgComb (nO s g) g.brg = true)
  (hI : ∀ e ∈ brgIds (ltabOf s g) g.brg, IdHolds (s.mat A) s.rows s.cols e)
  (cs : List ℕ) (hcs : ∀ c ∈ cs, 0 < c ∧ c ≤ nO s g) (hcov : cutsCovered g.ans g.brg cs = true)

local notation "GC" => BrAll.checks Z hO
local notation "GI" => BrAll.inputsOn Z HA cutZo (cutZo_ol Z HA) hO
local notation "BR" => origBridges Z.E hne hC hI cs
local notation "IC" => cutIdx Z.E hne hC hI cs hcs hcov
local notation "GO" => real (gl (origR M cs) (Empty.elim : Empty → M.C))

/-- **An answer at the words of the cut letters of two paths decodes into the span** (Section 44):
placed between the bridges at the ends, its decoded value lies in the span of any set containing the decoded values
of the decoding entries. -/
theorem block_mem (hD : Dt.Matches) (hck : M.ListedChecksAt Dt) (hok : s.SymShapeOK) (hJ : M.JointFibres Dt)
    (hu : s.univB = true) (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas) (hA : ActAll s)
    (hns : s.nsym ≤ s.dims.length) (la lY : List ℕ) (hla : ∀ c ∈ la, c = 0 ∨ c ∈ cs)
    (hlY : ∀ c ∈ lY, c = 0 ∨ c ∈ cs) (ℓ r : ℕ) (hℓ : s.cols ℓ = M.r.osz (GO (origW cs lY)))
    (hr : s.rows r = M.r.osz (GO (origW cs la))) (S : Set FM)
    (hqp : ∀ e ∈ decEnts s g bas la lY ℓ r, queriesPresent s e.1 = true)
    (hdec : ∀ e ∈ decEnts s g bas la lY ℓ r, ∀ N R : FM,
      Pushes (s.mat A) s.rows s.cols e.2.2.1 (s.rows ℓ, e.2.1.1 * (decRV s e * e.2.1.2), N) →
      Pushes (s.mat A) s.rows s.cols e.2.2.2 (e.2.1.1 * (decRU s e * e.2.1.2), s.cols r, R) →
      ∀ h ∈ M.hterms (s.odec e.1.1.1) (s.odec e.1.2.1) (s.canonS e.1.1.2) (s.canonS e.1.2.2),
        decVal s e (s.rows ℓ) (s.cols r) N R (M.r.read h) ∈ S)
    (i k : Fin g.brg.length) (p : Spaces.Graded.Cut.Paths BR (Spaces.Graded.Cut.flatW (origW cs la)) i k)
    (q : Spaces.Graded.Cut.Paths BR (Spaces.Graded.Cut.flatW (origW cs lY)) i k)
    {F : mreal GC GI (inWord GC GI ((cutLetters p).map IC)) ⟶ mreal GC GI (inWord GC GI ((cutLetters q).map IC))}
    (hF : F ∈ Ans GC GI (inWord GC GI ((cutLetters p).map IC)) (inWord GC GI ((cutLetters q).map IC)))
    (e1 : real (Spaces.Graded.Cut.Lc BR) (Spaces.Graded.Cut.Pw BR _ i k p) =
      mreal GC GI (inWord GC GI ((cutLetters p).map IC)))
    (e2 : mreal GC GI (inWord GC GI ((cutLetters q).map IC)) =
      real (Spaces.Graded.Cut.Lc BR) (Spaces.Graded.Cut.Pw BR _ i k q)) :
    RowsRd.sandwich (M := M) (s.rows ℓ) (M.r.osz (GO (origW cs lY))) (s.cols r) (M.r.osz (GO (origW cs la)))
      (s.mat A ℓ) (s.mat A r) _ _
      (Spaces.Graded.Cut.phiW (origR M cs) Empty.elim (origW cs la) ≫ Spaces.Graded.Cut.ambG ((BR).a i) ((BR).a k) ≫
        (BR).Db i ◁ ((Spaces.Graded.Cut.J BR _ i k p ≫ eqToHom e1 ≫ F ≫ eqToHom e2 ≫
          M.d.adjoint (Spaces.Graded.Cut.J BR _ i k q)) ▷ (BR).Db' k) ≫
        M.d.adjoint (Spaces.Graded.Cut.ambG ((BR).a i) ((BR).a k)) ≫
          M.d.adjoint (Spaces.Graded.Cut.phiW (origR M cs) Empty.elim (origW cs lY))) ∈ Submodule.span ℂ S := by
  have H := origBridges_rd Z.E hne hC hI cs hcs
  have hV := Z.E.hV
  have hZo := cutZo_ol Z HA
  have h0 : 0 ∉ cs := fun h => absurd (hcs 0 h).1 (lt_irrefl 0)
  have hlc : ∀ x : OrigA cs, origC cs x ≠ 0 := by
    rintro (e | j)
    · exact e.elim
    · exact (hcs _ (List.get_mem _ _)).1.ne'
  have hfx : fltC la = (Spaces.Graded.Cut.flatW (origW cs la)).map (origC cs) := by
    have h := fltC_codes hlc (la.map (origOf cs))
    rwa [origW_codes h0 hla] at h
  have hfy : fltC lY = (Spaces.Graded.Cut.flatW (origW cs lY)).map (origC cs) := by
    have h := fltC_codes hlc (lY.map (origOf cs))
    rwa [origW_codes h0 hlY] at h
  have hX0 : (cutLetters p).map IC ≠ [] := fun h => cutLetters_ne_nil BR p (List.map_eq_nil_iff.1 h)
  have hY0 : (cutLetters q).map IC ≠ [] := fun h => cutLetters_ne_nil BR q (List.map_eq_nil_iff.1 h)
  have hpe : pathEnts g.ans g.brg (fltC la) i.val k.val (pathIdx BR Fin.val p) =
      ((cutLetters p).map IC).map Fin.val := by
    rw [hfx]; exact pathEnts_cut Z.E hne hC hI cs hcs hcov _ i k p
  have hqe : pathEnts g.ans g.brg (fltC lY) i.val k.val (pathIdx BR Fin.val q) =
      ((cutLetters q).map IC).map Fin.val := by
    rw [hfy]; exact pathEnts_cut Z.E hne hC hI cs hcs hcov _ i k q
  have hp' : pathIdx BR Fin.val p ∈ allPaths g.brg.length (fltC la).length := by
    rw [hfx, List.length_map]; exact pathIdx_mem Z.E hne hC hI cs hcs _ i k p
  have hq' : pathIdx BR Fin.val q ∈ allPaths g.brg.length (fltC lY).length := by
    rw [hfy, List.length_map]; exact pathIdx_mem Z.E hne hC hI cs hcs _ i k q
  have hx := Z.nstr_inWord HA cutZo hZo hO ((cutLetters p).map IC)
  have hy := Z.nstr_inWord HA cutZo hZo hO ((cutLetters q).map IC)
  -- the decoded value as a linear functional of the answer
  let Φ := (RowsRd.sandwich (M := M) (s.rows ℓ) (M.r.osz (GO (origW cs lY))) (s.cols r)
      (M.r.osz (GO (origW cs la))) (s.mat A ℓ) (s.mat A r) _ _).comp
    ((sandC (Spaces.Graded.Cut.phiW (origR M cs) Empty.elim (origW cs la) ≫
        Spaces.Graded.Cut.ambG ((BR).a i) ((BR).a k))
      (M.d.adjoint (Spaces.Graded.Cut.ambG ((BR).a i) ((BR).a k)) ≫
        M.d.adjoint (Spaces.Graded.Cut.phiW (origR M cs) Empty.elim (origW cs lY)))).comp
      (whiskC ((BR).Db i) ((BR).Db' k) (Spaces.Graded.Cut.J BR _ i k p ≫ eqToHom e1)
        (eqToHom e2 ≫ M.d.adjoint (Spaces.Graded.Cut.J BR _ i k q))))
  suffices hΦF : Φ F ∈ Submodule.span ℂ S by
    convert hΦF using 1
    simp only [Φ, LinearMap.comp_apply, sandC_apply, whiskC_apply, Category.assoc]
  by_cases hxy : (reducePath g.fac (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val))).2 =
      (reducePath g.fac (nsL g.fac g.ans (((cutLetters q).map IC).map Fin.val))).2
  · obtain ⟨PM, hPMc, hPMe⟩ := Z.exists_path_from (nstr GC GI (inWord GC GI ((cutLetters p).map IC)))
    obtain ⟨PL, hPLc, hPLe⟩ := Z.exists_path_from (nstr GC GI (inWord GC GI ((cutLetters q).map IC)))
    obtain ⟨M1, M2, M3⟩ := Z.rd_pathT PM
    obtain ⟨L1, L2, L3⟩ := Z.rd_pathT PL
    rw [hx] at hPMc hPMe M1 M2 M3
    rw [hy] at hPLc hPLe L1 L2 L3
    rw [hPMc] at M1 M2 M3
    rw [hPLc] at L1 L2 L3
    have hlast : PL.last = PM.last :=
      List.map_injective_iff.2 (cl_injective Z.Φ) (by rw [← hPLe, ← hPMe, hxy])
    have hirr : Z.Φ.Irreducible PM.last := by
      obtain ⟨w', hw1, -, hw3⟩ := reducePath_spec Z.Φ (nstr GC GI (inWord GC GI ((cutLetters p).map IC)))
      rw [Z.hΦ, hx, hPMe] at hw1
      rw [List.map_injective_iff.2 (cl_injective Z.Φ) hw1]
      exact hw3
    -- the presentations of the conjugated objects, moved to right-nested words
    let PA := nestP (presTens (Z.flatNobj HA cutZo hZo hO ((cutLetters p).map IC)) (Z.flatPath PM))
    let PB := nestP (presTens (presTens (Z.flatNobj HA cutZo hZo hO ((cutLetters q).map IC)) (Z.flatPath PL))
      (Z.flatPv PM.last))
    have hAm : PObj.Mem PA.obj ((nobj GC GI (inWord GC GI ((cutLetters p).map IC))).tensor (PM.obj Z.rules)) (𝟙 _) :=
      ((PSim.tens (Z.flatNobj_sim HA cutZo hZo hO _) (Z.flatPath_sim PM)).trans (nestP_sim _)).2
    have hBm : PObj.Mem (((nobj GC GI (inWord GC GI ((cutLetters q).map IC))).tensor (PL.obj Z.rules)).tensor
        (Spaces.Graded.strS Z.ltr PM.last).pv) PB.obj (𝟙 _) :=
      ((PSim.tens (PSim.tens (Z.flatNobj_sim HA cutZo hZo hO _) (Z.flatPath_sim PL)) (Z.flatPv_sim PM.last)).trans
        (nestP_sim _)).1
    refine ans_decode hF PL PM hlast rfl hirr PA PB hAm hBm Φ _ fun u v gg hgg => ?_
    -- the summand forms
    have hJu : ∀ u' : (presTens (Z.flatNobj HA cutZo hZo hO ((cutLetters p).map IC)) (Z.flatPath PM)).ι,
        ∃ t ∈ pairsT VV (noJ VV g.lets g.wraps g.fac g.ans (((cutLetters p).map IC).map Fin.val))
          (pathT VV g.lets g.wraps g.rules g.fac
            (reducePath g.fac (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val))).1
            (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val))).2.1,
        Rd t ((presTens (Z.flatNobj HA cutZo hZo hO ((cutLetters p).map IC)) (Z.flatPath PM)).j u') := fun u' => by
      obtain ⟨t1, h1, r1⟩ := Z.rd_noJ HA cutZo hZo hO _ u'.1
      obtain ⟨t2, h2, r2⟩ := M2 u'.2
      exact ⟨_, mem_pairsT h1 h2, Reads.ttens Z.E.hV r1 r2 (good_greal Z.E.hsym _) (good_greal Z.E.hsym _)⟩
    have hJv : ∀ v' : (presTens (presTens (Z.flatNobj HA cutZo hZo hO ((cutLetters q).map IC)) (Z.flatPath PL))
        (Z.flatPv PM.last)).ι,
        ∃ t ∈ pairsT VV (pairsT VV (noJ VV g.lets g.wraps g.fac g.ans (((cutLetters q).map IC).map Fin.val))
          (pathT VV g.lets g.wraps g.rules g.fac
            (reducePath g.fac (nsL g.fac g.ans (((cutLetters q).map IC).map Fin.val))).1
            (nsL g.fac g.ans (((cutLetters q).map IC).map Fin.val))).2.1)
          (pvT VV g.lets g.wraps (reducePath g.fac (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val))).2),
        Rd t ((presTens (presTens (Z.flatNobj HA cutZo hZo hO ((cutLetters q).map IC)) (Z.flatPath PL))
          (Z.flatPv PM.last)).j v') := fun v' => by
      obtain ⟨t1, h1, r1⟩ := Z.rd_noJ HA cutZo hZo hO _ v'.1.1
      obtain ⟨t2, h2, r2⟩ := L2 v'.1.2
      obtain ⟨t3, h3, r3⟩ := Z.rd_pvT PM.last v'.2
      rw [← hPMe] at h3
      exact ⟨_, mem_pairsT (mem_pairsT h1 h2) h3, Reads.ttens Z.E.hV
        (Reads.ttens Z.E.hV r1 r2 (good_greal Z.E.hsym _) (good_greal Z.E.hsym _)) r3
        (good_greal Z.E.hsym _) (good_greal Z.E.hsym _)⟩
    obtain ⟨tu, htuL, htu0⟩ := hJu u
    obtain ⟨tv, htvL, htv0⟩ := hJv v
    have htu : Rd tu (PA.j u) := Reads.comp_triv htu0 (triv_toNest_hom M _)
    have htv : Rd tv (PB.j v) := Reads.comp_triv htv0 (triv_toNest_hom M _)
    have hPu : s.canonG tu.2.1 = PA.P u := by
      rw [htu0.2.1, M.ol_greal]; exact canonG_gl _
    have hPv : s.canonG tv.2.1 = PB.P v := by
      rw [htv0.2.1, M.ol_greal]; exact canonG_gl _
    -- the objects
    obtain ⟨oA, gA⟩ := Z.ol_nobj HA cutZo hZo hO _ hX0
    obtain ⟨oB, gB⟩ := Z.ol_nobj HA cutZo hZo hO _ hY0
    obtain ⟨hv1, -, gv, -, -, -⟩ := rd_strand Z.E Z.Φ Z.HL PM.last
    rw [← hPMe] at hv1
    obtain ⟨-, -, gys, -, -, -⟩ := rd_strand Z.E Z.Φ Z.HL (nstr GC GI (inWord GC GI ((cutLetters q).map IC)))
    have gM := Z.good_obj PM
    have gL := Z.good_obj PL
    have gPu : GoodOb M.r (nO s g) (Gw (PA.P u)) := good_greal Z.E.hsym _
    have gPv : GoodOb M.r (nO s g) (Gw (PB.P v)) := good_greal Z.E.hsym _
    have gDi := H.good_D i
    have gD'k := H.good_D' k
    -- the form before the block reads the map before it
    have k1 : Rd (phiWC VV la) (Spaces.Graded.Cut.phiW (origR M cs) Empty.elim (origW cs la)) := by
      have h := H.rd_phiWC hlc (la.map (origOf cs))
      rwa [origW_codes h0 hla] at h
    have k2 := H.rd_ambGT (Spaces.Graded.Cut.flatW (origW cs la)) i k
    rw [← hfx] at k2
    have kJ := H.rd_JT (Spaces.Graded.Cut.flatW (origW cs la)) i k p
    rw [← hfx] at kJ
    have kN := Z.rd_nmapT HA cutZo hZo hO _ hX0
    have kMt := Z.rd_mapTo PM rfl M1
    have kα := Reads.tassoc_i' hV gA gM gv oA M3.symm hv1
    have kj := Reads.twr' hV htu gPu gv hv1
    have hT1 := Reads.tcomp kJ (Reads.triv_comp (Reads.tcomp kN (Reads.tcomp (Reads.twl' hV gA oA kMt
      (gM.tensor gv)) (Reads.tcomp kα kj))) (M.r.triv_eqToHom e1))
    have k3 := Reads.twl' hV gDi (H.D i) (Reads.twr' hV hT1 (gPu.tensor gv) gD'k (H.D' k))
      ((gPu.tensor gv).tensor gD'k)
    have k4 := Reads.twl' hV gDi (H.D i) (Reads.tassoc' hV gPu gv gD'k htu.2.1.symm hv1 (H.D' k))
      (gPu.tensor (gv.tensor gD'k))
    have hpre : Rd (decPre s g la i.val k.val (pathIdx BR Fin.val p) (((cutLetters p).map IC).map Fin.val)
        (pathT VV g.lets g.wraps g.rules g.fac
          (reducePath g.fac (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val))).1
          (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val)))
        (strandOf VV g.lets (reducePath g.fac (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val))).2) tu) _ :=
      Reads.tcomp k1 (Reads.tcomp k2 (Reads.tcomp k3 k4))
    -- the form after the block reads the map after it
    have k1' := Reads.twl' hV gDi (H.D i) (Reads.tassoc_i' hV gPv gv gD'k htv.2.1.symm hv1 (H.D' k))
      ((gPv.tensor gv).tensor gD'k)
    have kub := Z.rd_ubT PM.last (gB.tensor gL)
      (show M.r.ol ((nobj GC GI (inWord GC GI ((cutLetters q).map IC))).X ⊗ (PL.obj Z.rules).X) =
        noL VV g.lets g.fac g.ans (((cutLetters q).map IC).map Fin.val) ++
          (pathT VV g.lets g.wraps g.rules g.fac
            (reducePath g.fac (nsL g.fac g.ans (((cutLetters q).map IC).map Fin.val))).1
            (nsL g.fac g.ans (((cutLetters q).map IC).map Fin.val))).2.2 by rw [M.r.ol_tensor, oB, L3])
      (Reads.tadj htv)
    rw [← hPMe] at kub
    have kα' := Reads.tassoc' hV gB gL gv oB L3.symm hv1
    have kLm := Z.rd_mapTo PL hlast L1
    have kL := Reads.twl' hV gB oB (Reads.tadj kLm) gys
    have kNy := Reads.tadj (Z.rd_nmapT HA cutZo hZo hO _ hY0)
    have kJq := H.rd_JT (Spaces.Graded.Cut.flatW (origW cs lY)) i k q
    rw [← hfy] at kJq
    have kJq' := Reads.triv_comp (Reads.tadj kJq) (M.r.triv_eqToHom e2)
    have hT2 := Reads.tcomp kub (Reads.tcomp kα' (Reads.tcomp kL (Reads.tcomp kNy kJq')))
    have k2' := Reads.twl' hV gDi (H.D i) (Reads.twr' hV hT2 (H.good_Lo _ i k) gD'k (H.D' k))
      ((H.good_Lo _ i k).tensor gD'k)
    have k3' := H.rd_ambGT (Spaces.Graded.Cut.flatW (origW cs lY)) i k
    rw [← hfy] at k3'
    have k4' : Rd (phiWC VV lY) (Spaces.Graded.Cut.phiW (origR M cs) Empty.elim (origW cs lY)) := by
      have h := H.rd_phiWC hlc (lY.map (origOf cs))
      rwa [origW_codes h0 hlY] at h
    have hpost : Rd (decPost s g lY i.val k.val (pathIdx BR Fin.val q) (((cutLetters q).map IC).map Fin.val)
        (pathT VV g.lets g.wraps g.rules g.fac
          (reducePath g.fac (nsL g.fac g.ans (((cutLetters q).map IC).map Fin.val))).1
          (nsL g.fac g.ans (((cutLetters q).map IC).map Fin.val)))
        (strandOf VV g.lets (reducePath g.fac (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val))).2) tv) _ :=
      Reads.tcomp k1' (Reads.tcomp k2' (Reads.tcomp (Reads.tadj k3') (Reads.tadj k4')))
    -- the sizes of the identities beside the block
    have hm : szL (ltabOf s g).dimC [dC g.brg i.val] = M.r.osz ((BR).Db i) := by
      show _ = szL M.r.dim (M.r.ol ((BR).Db i))
      rw [← hV.szL_dimC gDi.2, H.D i]
    have hn : szL (ltabOf s g).dimC ((strandOf VV g.lets
        (reducePath g.fac (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val))).2).1 ++ [dPC g.brg k.val]) =
        M.r.osz ((Spaces.Graded.strS Z.ltr PM.last).V ⊗ (BR).Db' k) := by
      show _ = szL M.r.dim (M.r.ol ((Spaces.Graded.strS Z.ltr PM.last).V ⊗ (BR).Db' k))
      rw [← hV.szL_dimC (gv.tensor gD'k).2, M.r.ol_tensor, hv1, H.D' k]
    -- the entries
    have hE : ∀ pb ∈ encBlocks s bas tu.2.1, ∀ qb ∈ encBlocks s bas tv.2.1,
        (((pb.1, pb.2.1), (qb.1, qb.2.1)), (szL (ltabOf s g).dimC [dC g.brg i.val],
          szL (ltabOf s g).dimC ((strandOf VV g.lets
            (reducePath g.fac (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val))).2).1 ++ [dPC g.brg k.val])),
          ([(0, ℓ, 0)] ++ (decPost s g lY i.val k.val (pathIdx BR Fin.val q) (((cutLetters q).map IC).map Fin.val)
              (pathT VV g.lets g.wraps g.rules g.fac
                (reducePath g.fac (nsL g.fac g.ans (((cutLetters q).map IC).map Fin.val))).1
                (nsL g.fac g.ans (((cutLetters q).map IC).map Fin.val)))
              (strandOf VV g.lets (reducePath g.fac (nsL g.fac g.ans
                (((cutLetters p).map IC).map Fin.val))).2) tv).2.2 ++ [(2, 0, 0)] ++
            KT (szL (ltabOf s g).dimC [dC g.brg i.val]) (szL (ltabOf s g).dimC ((strandOf VV g.lets
              (reducePath g.fac (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val))).2).1 ++
                [dPC g.brg k.val])) (qb.2.2 ++ [(4, 0, 0)]) ++ [(2, 0, 0)],
          KT (szL (ltabOf s g).dimC [dC g.brg i.val]) (szL (ltabOf s g).dimC ((strandOf VV g.lets
              (reducePath g.fac (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val))).2).1 ++
                [dPC g.brg k.val])) pb.2.2 ++
            ((decPre s g la i.val k.val (pathIdx BR Fin.val p) (((cutLetters p).map IC).map Fin.val)
              (pathT VV g.lets g.wraps g.rules g.fac
                (reducePath g.fac (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val))).1
                (nsL g.fac g.ans (((cutLetters p).map IC).map Fin.val)))
              (strandOf VV g.lets (reducePath g.fac (nsL g.fac g.ans
                (((cutLetters p).map IC).map Fin.val))).2) tu).2.2 ++ [(0, r, 0)] ++ [(2, 0, 0)]) ++
            [(2, 0, 0)])) ∈ decEnts s g bas la lY ℓ r := by
      intro pb hpb qb hqb
      unfold decEnts
      refine List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, List.mem_flatMap.2 ⟨k.val,
        List.mem_range.2 k.isLt, List.mem_flatMap.2 ⟨_, hp', List.mem_flatMap.2 ⟨_, hq', ?_⟩⟩⟩⟩
      unfold decEntsAt
      simp only []
      rw [hpe, hqe, ite_eq_left hxy]
      exact List.mem_flatMap.2 ⟨tu, htuL, List.mem_flatMap.2 ⟨tv, htvL, List.mem_flatMap.2 ⟨pb, hpb,
        List.mem_map.2 ⟨qb, hqb, rfl⟩⟩⟩⟩
    have key := whisk_mem hD hck hok hJ hu hk hb hA hns _ S ℓ r hqp hdec tu.2.1 tv.2.1 hPu hPv hpre hpost
      _ _ hm hn hℓ hr hE hgg
    have hw : (gg ▷ (Spaces.Graded.strS Z.ltr PM.last).V) ▷ (BR).Db' k =
        (α_ _ _ _).hom ≫ gg ▷ ((Spaces.Graded.strS Z.ltr PM.last).V ⊗ (BR).Db' k) ≫ (α_ _ _ _).inv := by
      rw [MonoidalCategory.whiskerRight_tensor]; simp
    convert key using 1
    simp only [Φ, LinearMap.comp_apply, sandC_apply, whiskC_apply, Category.assoc, comp_whiskerRight,
      whiskerLeft_comp, hw]
  · have hgr : Z.Φ.grade (nstr GC GI (inWord GC GI ((cutLetters p).map IC))) ≠
        Z.Φ.grade (nstr GC GI (inWord GC GI ((cutLetters q).map IC))) := by
      intro hg
      apply hxy
      obtain ⟨wx, hwx1, hwx2, hwx3⟩ := reducePath_spec Z.Φ (nstr GC GI (inWord GC GI ((cutLetters p).map IC)))
      obtain ⟨wy, hwy1, hwy2, hwy3⟩ := reducePath_spec Z.Φ (nstr GC GI (inWord GC GI ((cutLetters q).map IC)))
      have hu' := Z.Φ.reduce_unique (nstr_valid GC GI _) (nstr_valid GC GI _) hg hwx2 hwy2 hwx3 hwy3
      rw [Z.hΦ, hx] at hwx1
      rw [Z.hΦ, hy] at hwy1
      rw [hwx1, hwy1, hu']
    rw [hF.1 hgr, map_zero]
    exact Submodule.zero_mem _

include Z HA hO hne hC hI hcs hcov in
/-- **The decoded values of the original maps lie in the span** (Section 44, Theorem 44.4): when
the answer tests of the blocks of the listed generators and of the comparisons pass, the decoded value
`M_ℓ · read f · M_r` of every map `f` generated by the listed generators, from the word of a column to the tested
word, lies in the span of any set containing the decoded values of the decoding entries. -/
theorem decoded_span (hD : Dt.Matches) (hck : M.ListedChecksAt Dt) (hok : s.SymShapeOK) (hJ : M.JointFibres Dt)
    (hu : s.univB = true) (hk : 0 < s.kdim) {bas : List ℕ} (hb : BasisOK (s := s) (A := A) bas) (hA : ActAll s)
    (hns : s.nsym ≤ s.dims.length) (gens : List (List ℕ × List ℕ × TM))
    (hgc : ∀ e ∈ gens, ∀ c ∈ e.1 ++ e.2.1, c = 0 ∨ c ∈ cs)
    (hgt : ∀ e ∈ gens, ∀ t ∈ blockTestsT VV g.lets g.wraps g.rules g.fac g.ans g.brg e.1 e.2.1 e.2.2,
      TestOK s A g t)
    (hct : ∀ t ∈ compTestsT VV g.lets g.wraps g.rules g.fac g.ans g.brg cs, TestOK s A g t)
    (la lY : List ℕ) (hla : ∀ c ∈ la, c = 0 ∨ c ∈ cs) (hlY : ∀ c ∈ lY, c = 0 ∨ c ∈ cs) (ℓ r : ℕ)
    (hℓ : s.cols ℓ = M.r.osz (GO (origW cs lY))) (hr : s.rows r = M.r.osz (GO (origW cs la))) (S : Set FM)
    (hqp : ∀ e ∈ decEnts s g bas la lY ℓ r, queriesPresent s e.1 = true)
    (hdec : ∀ e ∈ decEnts s g bas la lY ℓ r, ∀ N R : FM,
      Pushes (s.mat A) s.rows s.cols e.2.2.1 (s.rows ℓ, e.2.1.1 * (decRV s e * e.2.1.2), N) →
      Pushes (s.mat A) s.rows s.cols e.2.2.2 (e.2.1.1 * (decRU s e * e.2.1.2), s.cols r, R) →
      ∀ h ∈ M.hterms (s.odec e.1.1.1) (s.odec e.1.2.1) (s.canonS e.1.1.2) (s.canonS e.1.2.2),
        decVal s e (s.rows ℓ) (s.cols r) N R (M.r.read h) ∈ S)
    {f : GO (origW cs la) ⟶ GO (origW cs lY)} (hf : Generated M.d (origG cs gens) f) :
    RowsRd.sandwich (M := M) (s.rows ℓ) (M.r.osz (GO (origW cs lY))) (s.cols r) (M.r.osz (GO (origW cs la)))
      (s.mat A ℓ) (s.mat A r) _ _ f ∈ Submodule.span ℂ S := by
  apply Spaces.Graded.Cut.gen_decode BR f
  intro i k p q
  have hb0 := blocks_ans Z HA hO hne hC hI cs hcs hcov gens hgc hgt hct hf i k p q
  have hF := ans_cast (liftV_Pw GC GI BR IC _ i k p) (liftV_Pw GC GI BR IC _ i k q) hb0
  have E1 : real (Spaces.Graded.Cut.Lc BR) (Spaces.Graded.Cut.Pw BR _ i k p) =
      mreal GC GI (inWord GC GI ((cutLetters p).map IC)) :=
    (real_liftV GC GI (cutIn GC GI BR IC) (cutIdx_Z Z HA hO hne hC hI cs hcs hcov) _).symm.trans
      (congrArg (mreal GC GI) (liftV_Pw GC GI BR IC _ i k p))
  have E2 : mreal GC GI (inWord GC GI ((cutLetters q).map IC)) =
      real (Spaces.Graded.Cut.Lc BR) (Spaces.Graded.Cut.Pw BR _ i k q) :=
    (congrArg (mreal GC GI) (liftV_Pw GC GI BR IC _ i k q)).symm.trans
      (real_liftV GC GI (cutIn GC GI BR IC) (cutIdx_Z Z HA hO hne hC hI cs hcs hcov) _)
  have key := block_mem Z HA hO hne hC hI cs hcs hcov hD hck hok hJ hu hk hb hA hns la lY hla hlY ℓ r hℓ hr S hqp
    hdec i k p q hF E1 E2
  convert key using 1
  unfold liftMV
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end Decode

end SymPlGH.Decision.Compile.Bal.Graded
