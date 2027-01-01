module

public import SymPlGH.Evaluation.Odd.Record.HullProductMain
public import SymPlGH.Evaluation.Odd.Record.DiagWordAlgebra

/-!
# The site coordinates of a product of blocks on a built family

Theorem 15.20 (the density is the product of pure densities on the groups of external positions of the individual
vertices; in the super case one reorders by the symmetry first).

In the coordinates of the sites `(E_{s_1 s'_1}, …)` the density of a spinor carries the Koszul exponent `signExp`
(`spinorDensity`). For a homogeneous block put in a gap of a spinor (the graded insertion of `blkProd_insert`) the
Koszul sign of the block past the later sites cancels against the exponents of the site coordinates on the support
of the block: in the coordinates of the sites the density of the insertion is the plain insertion of the two
densities. So on a built family (`Built`) the density of a product of homogeneous blocks with the Koszul sign
(`blkProd`) is, at every site coordinate, the product over the blocks of their own site densities at their positions
(`density_blkProd`). The Koszul exponent of a site coordinate restricted to a list of positions is `siteSignL`; the
site density of a block at a pair of index lists is `densL`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace HullProduct

open SymPlGH.Evaluation.Odd.Overlap (sgn)
open scoped BigOperators

/-! ## The Koszul exponent of site coordinates at positions -/

/-- **The Koszul exponent of a site coordinate at the positions `pos`**, the row indices `r` and the column indices
`c`: the sum over the pairs `i < j` of positions of `|c_i| (|r_j| + |c_j|)`, for the parity profile `P`. -/
def siteSignL (P : ℕ → ℕ → ZMod 2) : List ℕ → List ℕ → List ℕ → ZMod 2
  | [], _, _ => 0
  | q :: pos, r, c => P q (c.getD q 0) * (pos.map fun q' => P q' (r.getD q' 0) + P q' (c.getD q' 0)).sum +
      siteSignL P pos r c

/-- The parity of the column indices at a list of positions. -/
def colPar (P : ℕ → ℕ → ZMod 2) (pos c : List ℕ) : ZMod 2 := (pos.map fun q => P q (c.getD q 0)).sum

/-- The parity of the row and column indices at a list of positions. -/
def rcPar (P : ℕ → ℕ → ZMod 2) (pos r c : List ℕ) : ZMod 2 :=
  (pos.map fun q => P q (r.getD q 0) + P q (c.getD q 0)).sum

/-- The column parity over joined positions is the sum of the column parities. -/
theorem colPar_append (P : ℕ → ℕ → ZMod 2) (c o₁ o₂ : List ℕ) :
    colPar P (o₁ ++ o₂) c = colPar P o₁ c + colPar P o₂ c := by
  unfold colPar
  rw [List.map_append, List.sum_append]

/-- The site sign over joined positions is the sum of the site signs and the product of the column parity of the first
part with the row and column parity of the second. -/
theorem siteSignL_append (P : ℕ → ℕ → ZMod 2) (r c : List ℕ) : ∀ o₁ o₂ : List ℕ,
    siteSignL P (o₁ ++ o₂) r c = siteSignL P o₁ r c + siteSignL P o₂ r c + colPar P o₁ c * rcPar P o₂ r c
  | [], o₂ => by simp [siteSignL, colPar]
  | q :: o₁, o₂ => by
    rw [List.cons_append, siteSignL, siteSignL, siteSignL_append P r c o₁ o₂, List.map_append, List.sum_append]
    simp only [colPar, rcPar, List.map_cons, List.sum_cons]
    ring

/-- **The Koszul exponent is read termwise along a map of positions.** -/
theorem siteSignL_map (P P' : ℕ → ℕ → ZMod 2) (g : ℕ → ℕ) (r c r' c' : List ℕ) :
    ∀ pos : List ℕ, (∀ q ∈ pos, P (g q) (r.getD (g q) 0) = P' q (r'.getD q 0) ∧
      P (g q) (c.getD (g q) 0) = P' q (c'.getD q 0)) →
      siteSignL P (pos.map g) r c = siteSignL P' pos r' c'
  | [], _ => rfl
  | q :: pos, h => by
    rw [List.map_cons, siteSignL, siteSignL, siteSignL_map P P' g r c r' c' pos fun q' hq' => h q' (by simp [hq'])]
    rw [(h q (by simp)).2, List.map_map]
    congr 2
    refine congrArg List.sum (List.map_congr_left fun q' hq' => ?_)
    simp only [Function.comp_apply]
    rw [(h q' (by simp [hq'])).1, (h q' (by simp [hq'])).2]

/-- The column parity at mapped positions equals the column parity of the corresponding profile and columns at the
positions. -/
theorem colPar_map (P P' : ℕ → ℕ → ZMod 2) (g : ℕ → ℕ) (c c' : List ℕ) (pos : List ℕ)
    (h : ∀ q ∈ pos, P (g q) (c.getD (g q) 0) = P' q (c'.getD q 0)) :
    colPar P (pos.map g) c = colPar P' pos c' := by
  unfold colPar
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun q hq => h q hq)

/-- The row and column parity at mapped positions equals that of the corresponding profile, rows and columns at the
positions. -/
theorem rcPar_map (P P' : ℕ → ℕ → ZMod 2) (g : ℕ → ℕ) (r c r' c' : List ℕ) (pos : List ℕ)
    (h : ∀ q ∈ pos, P (g q) (r.getD (g q) 0) = P' q (r'.getD q 0) ∧
      P (g q) (c.getD (g q) 0) = P' q (c'.getD q 0)) :
    rcPar P (pos.map g) r c = rcPar P' pos r' c' := by
  unfold rcPar
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun q hq => by
    simp only [Function.comp_apply]
    rw [(h q hq).1, (h q hq).2])

variable {p : ℕ} (spin : Fin p → ℕ) (parity : Fin p → ℕ → ZMod 2)

/-- The profile of `a :: U` at position `q + 1` is the profile of `U` at `q`. -/
theorem wordProfile_cons_succ (a : Fin p) (U : List (Fin p)) (q i : ℕ) :
    wordProfile parity (a :: U) (q + 1) i = wordProfile parity U q i := by
  unfold wordProfile
  simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]

/-- **The Koszul exponent of the density of a spinor at a site coordinate** is `siteSignL` over all the positions. -/
theorem signExp_siteIdx : ∀ {U : List (Fin p)} (s s' : WordIdx spin U),
    spinorDensity.signExp (siteIdx (parity := parity) s s') =
      siteSignL (wordProfile parity U) (List.range U.length) (wordIdxNats s) (wordIdxNats s')
  | [], _, _ => rfl
  | a :: U, s, s' => by
    change parity a s'.1.val * Overlap.wordParity (pieceSites spin parity) (siteIdx (parity := parity) s.2 s'.2) +
      spinorDensity.signExp (siteIdx (parity := parity) s.2 s'.2) = _
    rw [signExp_siteIdx s.2 s'.2, VerificationData.wordParity_eq_spinParity, rowOf_siteIdx, colOf_siteIdx,
      spinParity_eq_profile, spinParity_eq_profile, List.length_cons, List.range_succ_eq_map, siteSignL]
    have hshift := siteSignL_map (wordProfile parity (a :: U)) (wordProfile parity U) Nat.succ
      (wordIdxNats (U := a :: U) s) (wordIdxNats (U := a :: U) s') (wordIdxNats s.2) (wordIdxNats s'.2)
      (List.range U.length) (fun q _ => ⟨wordProfile_cons_succ parity a U q _, wordProfile_cons_succ parity a U q _⟩)
    rw [hshift]
    congr 1
    have h0 : wordProfile parity (a :: U) 0 ((wordIdxNats (U := a :: U) s').getD 0 0) = parity a s'.1.val := by
      simp [wordProfile, wordIdxNats]
    rw [h0, List.map_map, ← List.sum_map_add]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, wordProfile_cons_succ]
    rfl

/-! ## The site density of a block -/

/-- **The site density of a block** at the row and column index lists: the Koszul sign of its site coordinate times
its coordinate at the rows times the conjugate of its coordinate at the columns. -/
def densL (P : ℕ → ℕ → ZMod 2) (B : (List ℕ → ℂ) × List ℕ) (r c : List ℕ) : ℂ :=
  sgn ℂ (siteSignL P B.2 r c) * (B.1 (B.2.map fun q => r.getD q 0) * star (B.1 (B.2.map fun q => c.getD q 0)))

/-- The density of a block with mapped positions equals the density of the block at the corresponding profile, rows
and columns. -/
theorem densL_map (P P' : ℕ → ℕ → ZMod 2) (g : ℕ → ℕ) (r c r' c' : List ℕ) (B : (List ℕ → ℂ) × List ℕ)
    (h : ∀ q ∈ B.2, P (g q) (r.getD (g q) 0) = P' q (r'.getD q 0) ∧ P (g q) (c.getD (g q) 0) = P' q (c'.getD q 0))
    (hr : ∀ q ∈ B.2, r.getD (g q) 0 = r'.getD q 0) (hc : ∀ q ∈ B.2, c.getD (g q) 0 = c'.getD q 0) :
    densL P (B.1, B.2.map g) r c = densL P' B r' c' := by
  have er : (B.2.map g).map (fun q => r.getD q 0) = B.2.map fun q => r'.getD q 0 := by
    rw [List.map_map]
    exact List.map_congr_left fun q hq => hr q hq
  have ec : (B.2.map g).map (fun q => c.getD q 0) = B.2.map fun q => c'.getD q 0 := by
    rw [List.map_map]
    exact List.map_congr_left fun q hq => hc q hq
  unfold densL
  simp only
  rw [siteSignL_map P P' g r c r' c' B.2 h, er, ec]

/-! ## The site density of a product of blocks -/

/-- A basis tuple of a word with positive spin dimensions: the first basis vector at every letter. -/
def zeroIdx (hspin : ∀ a, 0 < spin a) : ∀ W : List (Fin p), WordIdx spin W
  | [] => ()
  | a :: W => (⟨0, hspin a⟩, zeroIdx hspin W)

/-- Blocks whose positions are the images of a family under `f` are blocks with those positions in the family and
mapped positions. -/
theorem split_map_snd {f : List ℕ → List ℕ} :
    ∀ (bl₁ : List ((List ℕ → ℂ) × List ℕ)) (ps : List (List ℕ)), bl₁.map Prod.snd = ps.map f →
      ∃ bl₀ : List ((List ℕ → ℂ) × List ℕ), bl₀.map Prod.snd = ps ∧ bl₁ = bl₀.map fun B => (B.1, f B.2)
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | B :: bl₁, q :: ps, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨bl₀, h₁, h₂⟩ := split_map_snd bl₁ ps h.2
    refine ⟨(B.1, q) :: bl₀, by simp [h₁], ?_⟩
    rw [List.map_cons, ← h₂, ← h.1]

/-- Blocks on the positions of a built step are the moved blocks of the earlier positions followed by one block on the
new group. -/
theorem split_blocks (l m : ℕ) (ps : List (List ℕ)) (bl : List ((List ℕ → ℂ) × List ℕ))
    (hbl : bl.map Prod.snd = ps.map (List.map (gapMove l m)) ++ [List.range' l m]) :
    ∃ (bl₀ : List ((List ℕ → ℂ) × List ℕ)) (H : List ℕ → ℂ), bl₀.map Prod.snd = ps ∧
      bl = bl₀.map (fun B => (B.1, B.2.map (gapMove l m))) ++ [(H, List.range' l m)] := by
  obtain ⟨bl₁, bl₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp hbl
  obtain ⟨B, rfl⟩ : ∃ B, bl₂ = [B] := by
    rcases bl₂ with _ | ⟨B, _ | ⟨B', bl₂⟩⟩
    · simp at h₂
    · exact ⟨B, rfl⟩
    · simp at h₂
  obtain ⟨bl₀, hbl₀, rfl⟩ := split_map_snd bl₁ ps h₁
  refine ⟨bl₀, B.1, hbl₀, ?_⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h₂
  rw [← h₂]

/-- The positions below `n + m` are those below `l`, the group `[l, l + m)` and the rest. -/
theorem range_split (n l m : ℕ) (hl : l ≤ n) :
    List.range (n + m) = List.range' 0 l ++ List.range' l m ++ List.range' (l + m) (n - l) := by
  rw [List.append_assoc, List.range'_append_1 (s := l) (m := m) (n := n - l)]
  have e := List.range'_append_1 (s := 0) (m := l) (n := m + (n - l))
  rw [Nat.zero_add] at e
  rw [e, List.range_eq_range']
  congr 1
  omega

/-- The positions below `n` are those below `l` and the rest. -/
theorem range_split' (n l : ℕ) (hl : l ≤ n) : List.range n = List.range' 0 l ++ List.range' l (n - l) := by
  have e := List.range'_append_1 (s := 0) (m := l) (n := n - l)
  rw [Nat.zero_add] at e
  rw [e, List.range_eq_range']
  congr 1
  omega

/-- Shifting `range' l k` by `m` gives `range' (l + m) k`. -/
theorem range'_shift (l m k : ℕ) : List.range' (l + m) k = (List.range' l k).map (· + m) := by
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  omega

/-- **The site density of a product of homogeneous blocks on a built family is the product of the site densities of
the blocks.** -/
theorem density_blkProd (hspin : ∀ a, 0 < spin a) : ∀ {n : ℕ} {ps : List (List ℕ)}, Built n ps →
    ∀ (U : List (Fin p)), U.length = n → ∀ (bl : List ((List ℕ → ℂ) × List ℕ)), bl.map Prod.snd = ps →
      (∀ B ∈ bl, HomogAt spin parity U B.2 B.1) → ∀ s s' : WordIdx spin U,
        sgn ℂ (siteSignL (wordProfile parity U) (List.range U.length) (wordIdxNats s) (wordIdxNats s')) *
          (blkProd (wordProfile parity U) bl (wordIdxNats s) *
            star (blkProd (wordProfile parity U) bl (wordIdxNats s'))) =
        (bl.map fun B => densL (wordProfile parity U) B (wordIdxNats s) (wordIdxNats s')).prod
  | _, _, .nil, U, hU, bl, hbl, _, s, s' => by
    have hU0 : U = [] := List.eq_nil_of_length_eq_zero hU
    subst hU0
    have hbl0 : bl = [] := List.map_eq_nil_iff.mp hbl
    subst hbl0
    simp [siteSignL, blkProd, invSum_nil, sgn]
  | _, _, .ins (n := n) (ps := ps) l m hl hB, U, hU, bl, hbl, hhom, s, s' => by
    obtain ⟨bl₀, H, hbl₀, rfl⟩ := split_blocks l m ps bl hbl
    have hlm : l + m ≤ U.length := by omega
    have hU' : (colW U l m).length = n := by rw [length_colW hlm]; omega
    set P := wordProfile parity U with hP
    set P' := wordProfile parity (colW U l m) with hP'
    have hmove : ∀ B ∈ bl₀, (B.1, B.2.map (gapMove l m)) ∈
        bl₀.map (fun B => (B.1, B.2.map (gapMove l m))) ++ [(H, List.range' l m)] :=
      fun B hB => List.mem_append_left _ (List.mem_map_of_mem hB)
    have hhom₀ : ∀ B ∈ bl₀, HomogAt spin parity (colW U l m) B.2 B.1 := by
      intro B hB
      obtain ⟨e, he⟩ := hhom _ (hmove B hB)
      refine ⟨e, fun s₁ hs₁ => ?_⟩
      obtain ⟨s₂, hs₂⟩ := (exists_wordIdx_iff spin U _).2
        (valid_insL spin hlm (valid_nats spin s₁) (valid_nats spin (zeroIdx spin hspin (wword U l m))))
      have hL : l + m ≤ (wordIdxNats s₂).length := by rw [length_nats]; exact hlm
      have hcol : colL (wordIdxNats s₂) l m = wordIdxNats s₁ := by
        rw [hs₂]
        exact colL_insL (by rw [length_nats, hU']; omega) (by rw [length_nats, length_wword hlm])
      have key : ∀ q, (wordIdxNats s₂).getD (gapMove l m q) 0 = (wordIdxNats s₁).getD q 0 := fun q => by
        rw [getD_gapMove_colL hL q, hcol]
      have h1 := he s₂ (by
        show B.1 ((B.2.map (gapMove l m)).map fun q => (wordIdxNats s₂).getD q 0) ≠ 0
        rw [List.map_map]
        simp only [Function.comp_def, key]
        exact hs₁)
      have e2 : ∀ q, P (gapMove l m q) ((wordIdxNats s₂).getD (gapMove l m q) 0) =
          P' q ((wordIdxNats s₁).getD q 0) := by
        intro q
        rw [key, hP, hP', wordProfile_gapMove parity hlm]
      rw [← h1, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun q _ => (e2 q).symm)
    have hH : HomogAt spin parity U (List.range' l m) H :=
      hhom _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨eH, heH⟩ := hH
    have hL : l + m ≤ (wordIdxNats s).length := by rw [length_nats]; exact hlm
    have hL' : l + m ≤ (wordIdxNats s').length := by rw [length_nats]; exact hlm
    have hLn : (wordIdxNats s).length = n + m := by rw [length_nats, hU]
    have hLn' : (wordIdxNats s').length = n + m := by rw [length_nats, hU]
    obtain ⟨t, ht⟩ := (exists_wordIdx_iff spin _ _).2 (valid_colL spin (l := l) (m := m) (valid_nats spin s))
    obtain ⟨t', ht'⟩ := (exists_wordIdx_iff spin _ _).2 (valid_colL spin (l := l) (m := m) (valid_nats spin s'))
    have IH := density_blkProd hspin hB (colW U l m) hU' bl₀ hbl₀ hhom₀ t t'
    rw [hU', ht, ht'] at IH
    have hperm₀ : (bl₀.flatMap Prod.snd).Perm (List.range n) := by
      rw [flatMap_snd_eq hbl₀]
      exact hB.perm
    -- the product with the last block, at the rows and at the columns
    have hins : ∀ (x : List ℕ), x.length = n + m →
        blkProd P (bl₀.map (fun B => (B.1, B.2.map (gapMove l m))) ++ [(H, List.range' l m)]) x =
          sgn ℂ (colPar P (List.range' l m) x * colPar P (List.range' (l + m) (n - l)) x) *
            (blkProd P' bl₀ (colL x l m) * H (winL x l m)) := by
      intro x hx
      have hxl : l + m ≤ x.length := by omega
      have ha : (x.take l).length = l := by simp only [List.length_take]; omega
      have hb' : (winL x l m).length = m := by unfold winL; simp only [List.length_take, List.length_drop]; omega
      have hac : (x.take l).length + (x.drop (l + m)).length = n := by
        simp only [List.length_take, List.length_drop]; omega
      have h := blkProd_insert P' P bl₀ H (x.take l) (winL x l m) (x.drop (l + m)) (by rw [hac]; exact hperm₀)
        (fun q hq i => wordProfile_colW_left parity hlm (by omega) i)
        (fun q hq i => by rw [hb']; exact wordProfile_colW_right parity hlm (by omega) i)
      rw [ha, hb', repL_split hxl] at h
      rw [h]
      congr 2
      congr 1
      · unfold colPar
        rw [List.range'_eq_map_range, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
        have hi' := List.mem_range.mp hi
        simp only [Function.comp_apply, winL, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
          hi', ↓reduceIte]
      · have hcl : (x.drop (l + m)).length = n - l := by simp only [List.length_drop]; omega
        unfold colPar
        rw [hcl, range'_shift, List.range'_eq_map_range, List.map_map, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
        simp only [Function.comp_apply]
        rw [hP, hP', ← wordProfile_colW_right parity hlm (by omega : l ≤ l + i)]
        congr 1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2
        omega
    rw [hins _ hLn, hins _ hLn']
    -- the decomposition of the Koszul exponent of the whole site coordinate
    set r := wordIdxNats s with hr
    set c := wordIdxNats s' with hc
    have hrel : ∀ x : List ℕ, x.length = n + m → ∀ q < l,
        P q (x.getD q 0) = P' q ((colL x l m).getD q 0) := by
      intro x hx q hq
      rw [hP, hP', wordProfile_colW_left parity hlm hq]
      congr 1
      have hq' : q < (x.take l).length := by simp only [List.length_take]; omega
      simp only [colL, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hq', List.getElem?_take]
      simp [hq]
    have hrel' : ∀ x : List ℕ, x.length = n + m → ∀ q, l ≤ q →
        P (q + m) (x.getD (q + m) 0) = P' q ((colL x l m).getD q 0) := by
      intro x hx q hq
      rw [hP, hP', wordProfile_colW_right parity hlm hq]
      congr 1
      rw [← getD_gapMove_colL (by omega) q]
      simp [gapMove, hq]
    have hS : siteSignL P (List.range U.length) r c =
        siteSignL P' (List.range n) (colL r l m) (colL c l m) + siteSignL P (List.range' l m) r c +
          colPar P (List.range' 0 l) c * rcPar P (List.range' l m) r c +
          colPar P (List.range' l m) c * rcPar P (List.range' (l + m) (n - l)) r c := by
      rw [hU, range_split n l m hl, range_split' n l hl, siteSignL_append, siteSignL_append, siteSignL_append]
      have e1 : siteSignL P (List.range' 0 l) r c = siteSignL P' (List.range' 0 l) (colL r l m) (colL c l m) := by
        have := siteSignL_map P P' id r c (colL r l m) (colL c l m) (List.range' 0 l) (fun q hq => by
          have hq' := (List.mem_range'_1.mp hq).2
          exact ⟨hrel r hLn q (by omega), hrel c hLn' q (by omega)⟩)
        rwa [List.map_id] at this
      have e2 : siteSignL P (List.range' (l + m) (n - l)) r c =
          siteSignL P' (List.range' l (n - l)) (colL r l m) (colL c l m) := by
        rw [range'_shift]
        exact siteSignL_map P P' (· + m) r c (colL r l m) (colL c l m) _ (fun q hq => by
          have hq' := (List.mem_range'_1.mp hq).1
          exact ⟨hrel' r hLn q hq', hrel' c hLn' q hq'⟩)
      have e3 : colPar P (List.range' 0 l) c = colPar P' (List.range' 0 l) (colL c l m) := by
        have := colPar_map P P' id c (colL c l m) (List.range' 0 l) (fun q hq => by
          have hq' := (List.mem_range'_1.mp hq).2
          exact hrel c hLn' q (by omega))
        rwa [List.map_id] at this
      have e4 : rcPar P (List.range' (l + m) (n - l)) r c =
          rcPar P' (List.range' l (n - l)) (colL r l m) (colL c l m) := by
        rw [range'_shift]
        exact rcPar_map P P' (· + m) r c (colL r l m) (colL c l m) _ (fun q hq => by
          have hq' := (List.mem_range'_1.mp hq).1
          exact ⟨hrel' r hLn q hq', hrel' c hLn' q hq'⟩)
      rw [colPar_append, e1, e2, e3, e4]
      ring
    rw [hS]
    -- the site density of the last block
    have hdx : densL P (H, List.range' l m) r c =
        sgn ℂ (siteSignL P (List.range' l m) r c) * (H (winL r l m) * star (H (winL c l m))) := by
      unfold densL
      simp only
      rw [range'_map_getD hL, range'_map_getD hL']
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hdx, List.map_map]
    have hold : ∀ B ∈ bl₀, ((fun B => densL P B r c) ∘ fun B => (B.1, B.2.map (gapMove l m))) B =
        densL P' B (colL r l m) (colL c l m) := by
      intro B _
      simp only [Function.comp_apply]
      refine densL_map P P' (gapMove l m) r c _ _ B (fun q _ => ⟨?_, ?_⟩) (fun q _ => getD_gapMove_colL hL q)
        (fun q _ => getD_gapMove_colL hL' q)
      · rw [getD_gapMove_colL hL q, hP, wordProfile_gapMove parity hlm]
      · rw [getD_gapMove_colL hL' q, hP, wordProfile_gapMove parity hlm]
    rw [List.map_congr_left hold, ← IH]
    by_cases hz : H (winL r l m) = 0 ∨ H (winL c l m) = 0
    · rcases hz with hz | hz <;> simp [hz]
    · push Not at hz
      obtain ⟨hzr, hzc⟩ := hz
      have hpr : colPar P (List.range' l m) r = eH := heH s (by rw [← hr, range'_map_getD hL]; exact hzr)
      have hpc : colPar P (List.range' l m) c = eH := heH s' (by rw [← hc, range'_map_getD hL']; exact hzc)
      have hrc : rcPar P (List.range' l m) r c = colPar P (List.range' l m) r + colPar P (List.range' l m) c := by
        unfold rcPar colPar
        rw [← List.sum_map_add]
      have hrcR : rcPar P (List.range' (l + m) (n - l)) r c =
          colPar P (List.range' (l + m) (n - l)) r + colPar P (List.range' (l + m) (n - l)) c := by
        unfold rcPar colPar
        rw [← List.sum_map_add]
      rw [hrc, hrcR, hpr, hpc]
      have h2 : eH + eH = 0 := by rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
      rw [h2, mul_zero, add_zero]
      simp only [star_mul', star_sgn_eq_sgn]
      set A := colPar P (List.range' (l + m) (n - l)) r
      set C := colPar P (List.range' (l + m) (n - l)) c
      set S₀ := siteSignL P' (List.range n) (colL r l m) (colL c l m)
      set S₁ := siteSignL P (List.range' l m) r c
      have hsgn : sgn ℂ (S₀ + S₁ + eH * (A + C)) * (sgn ℂ (eH * A) * sgn ℂ (eH * C)) = sgn ℂ S₀ * sgn ℂ S₁ := by
        rw [← sgnC_add, ← sgnC_add, ← sgnC_add]
        congr 1
        have h20 : (2 : ZMod 2) = 0 := rfl
        linear_combination (eH * A + eH * C) * h20
      calc sgn ℂ (S₀ + S₁ + eH * (A + C)) *
            (sgn ℂ (eH * A) * (blkProd P' bl₀ (colL r l m) * H (winL r l m)) *
              (sgn ℂ (eH * C) * (star (blkProd P' bl₀ (colL c l m)) * star (H (winL c l m)))))
          = (sgn ℂ (S₀ + S₁ + eH * (A + C)) * (sgn ℂ (eH * A) * sgn ℂ (eH * C))) *
              ((blkProd P' bl₀ (colL r l m) * star (blkProd P' bl₀ (colL c l m))) *
                (H (winL r l m) * star (H (winL c l m)))) := by ring
        _ = _ := by rw [hsgn]; ring

end HullProduct

end SymPlGH.Evaluation.Odd.Record
