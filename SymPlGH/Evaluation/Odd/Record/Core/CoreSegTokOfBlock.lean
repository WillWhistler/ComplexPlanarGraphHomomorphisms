module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegMarks

/-!
# The root token of a composite read off the block of its first arm, as a program

Lemma 14.36 (the nested fold of the island cores; polynomially many stored witnesses) and Section 14.

The segments of the island cores visited by the walk lie one after the other (`coreSegs`). Running the pass of the
blocks over the segment of every core with the blocks of the composites marked by the blocks of their first arms and
their root tokens (`coreMarkSegProgram`, `coreMarksProgram`), the marks are the pairs `armPairsStd` of the cores, each from its
first token and the index of its segment (`coreMarkSegProgram_run`, `coreMarksProgram_run`). The blocks of the first arms of all
the cores are distinct (`nodup_coreMarks`), so the root token of the composite whose first arm has a block is read off
the marks (`tokOfBlockGP`): at every composite called by the definitions of the segment of a visited core, it is the
root token of the composite (`tokOfBlockGP_call`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run)
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs foldDefBits foldDefsBits framePieceBits fibreRefBits
  frameDefBits)
open EvenProg (SubAt rootAt tokens_length_pos)

/-! ## Distinct blocks of consecutive segments -/

section Lists

/-- **Lists of pairs in consecutive ranges of first entries, each with distinct first entries, have distinct first
entries together.** -/
theorem nodup_flatten_ranges (L : List (List (ℕ × ℕ))) (B : ℕ → ℕ) (hB : Monotone B)
    (hr : ∀ i (hi : i < L.length), ∀ x ∈ L[i], B i ≤ x.1 ∧ x.1 < B (i + 1))
    (hnd : ∀ l ∈ L, (l.map Prod.fst).Nodup) : (L.flatten.map Prod.fst).Nodup := by
  induction L generalizing B with
  | nil => simp
  | cons l L ih =>
      rw [List.flatten_cons, List.map_append, List.nodup_append]
      refine ⟨hnd l (List.mem_cons_self), ih (fun i => B (i + 1)) (fun a b h => hB (by omega))
        (fun i hi x hx => hr (i + 1) (by simp; omega) x hx) (fun l' hl' => hnd l' (List.mem_cons_of_mem _ hl')), ?_⟩
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      obtain ⟨l', hl', hyl⟩ := List.mem_flatten.mp hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl'
      have h1 : x.1 < B 1 := (hr 0 (by simp) x hx).2
      have h2 := (hr (i + 1) (by simp; omega) y (by simpa using hyl)).1
      have h3 : B 1 ≤ B (i + 1) := hB (by omega)
      omega

/-- **The entry with a first entry**: in a list of pairs with distinct first entries holding `(b, t)`, the second
entries of the pairs with the first entry `b` are `[t]`. -/
theorem flatMap_fst_eq_of_nodup {l : List (ℕ × ℕ)} (hl : (l.map Prod.fst).Nodup) {b t : ℕ} (hx : (b, t) ∈ l) :
    l.flatMap (fun x => if x.1 = b then [x.2] else []) = [t] := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
      rw [List.map_cons, List.nodup_cons] at hl
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · have hnone : l.flatMap (fun x => if x.1 = b then [x.2] else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro z hz
          have : z.1 ≠ b := fun h => hl.1 (List.mem_map.mpr ⟨z, hz, h⟩)
          simp [this]
        simp [hnone]
      · have hne : y.1 ≠ b := fun h => hl.1 (List.mem_map.mpr ⟨(b, t), hx, h.symm⟩)
        simp [hne, ih hl.2 hx]

end Lists

/-! ## The marks of the segments of the cores -/

section Programs

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (nb nP nC : ℕ)

omit [Group H] in
/-- **The mark of a composite as a program**: the definition carrying the block of its first arm and its token. -/
def markCP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs 1)
    (prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (prodBitEncoding NB NB))) (foldDefsBits 1) :=
  EvenProg.singleProgram ((constant _ frameDefBits []).fanout ((optionSome (fibreRefBits 1)).comp
    (((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))).fanout
      (((projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _))).fanout
        (constant _ (finBitEncoding 1) 0)))))

omit [Group H] in
/-- The mark program computes the mark. -/
@[simp] theorem markCP_run (e : E) (y : ℕ × ℕ × H × H) (bf bg : ℕ) :
    (markCP eE).run (e, (y, (bf, bg))) = markC (fun t => t) y bf bg := by
  simp [markCP, markC, EvenProg.singleProgram_run]

/-- **The marks of the segment of a core, as a program**: the pass of the blocks over the segment, the blocks of the
composites marked, every block of width `coreWidth` for the starts. -/
def coreMarkSegProgram : Program ((E × ℕ × ℕ) × (H × H) × ℕ) (FoldDefs 1) (segDefsInBits eE H) (foldDefsBits 1) :=
  segDefsP eE eA toksP tagP startP offP islCP inPtP outPtP (coreWidth nb nP nC) (markCP eE)
    (constant _ _ []) (constant _ _ [])

/-- **The marks of the segment of a core are the blocks of the first arms of its composites with their root tokens**
(`armPairsStd` from the first token of the segment and its index), for a subterm `U` whose `m` tokens are those of the
environment from the token `a`, with the data of its nodes at their root tokens for the walk of the nested fold. -/
theorem coreMarkSegProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (leafL : ℕ → Bool) (e : E) (a m w : ℕ) (U : CExpr S) (ρ σ : H) (base : ℕ) (hm : m = U.tokens.length)
    (hlen : a + m ≤ (toksP.run e).length)
    (Ht : SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries (isLeafC leafL) e U a w) :
    (coreMarkSegProgram eE eA toksP tagP startP offP inPtP outPtP islCP nb nP nC).run ((e, a, m), (ρ, σ), base) =
      (armPairsStd carries (isLeafC leafL) (coreWidth nb nP nC) U (a, base)).map (markOfPair fun t => t) := by
  have hN : (((toksP.run e).drop a).take m).length = U.tokens.length := by
    rw [List.length_take, List.length_drop]
    omega
  have Hs := TokenFacts.shift Ht
  simp only [coreMarkSegProgram, segDefsP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  rw [EvenProg.siteDefsProgram_run, EvenProg.segSitesProgram_run, EvenProg.segToksProgram_run, hN]
  simp only [EvenProg.segTagProgram_run, EvenProg.segStartProgram_run, EvenProg.segOffProgram_run, EvenProg.segIslProgram_run,
    segBlock2Program_run, Program.comp_run, segSiteAtProgram_run, constant_run, markCP_run]
  rw [tokenSites_eq inProgram outP carries (isLeafC leafL) (fun p => tagP.run (e, a + p))
    (fun p => startP.run (e, a + p) - a) (fun p => islCP.run (e, a + p)) (fun p => inPtP.run (e, a + p))
    (fun p => outPtP.run (e, a + p)) U Hs.tagC Hs.tagT Hs.tagL Hs.isl Hs.start Hs.inPt Hs.outPt]
  unfold siteDefsT
  have key := flatMap_tokenBlock_marks inProgram outP carries (isLeafC leafL) (coreWidth nb nP nC) base
    (fun p => tagP.run (e, a + p)) (fun p => startP.run (e, a + p) - a) (fun p => islCP.run (e, a + p))
    (fun p => offP.run (e, a + p)) (tokenSitesOf inProgram outP carries (isLeafC leafL) U ρ σ) (fun t => a + t) U
    Hs.tagC Hs.tagT Hs.tagL Hs.isl Hs.start U 0 0 SubAt.refl ρ σ (fun i _ => by rw [Nat.zero_add])
  rw [siteCount_zero, Nat.mul_zero, Nat.add_zero] at key
  have hshift := armPairsStd_shift carries (isLeafC leafL) (coreWidth nb nP nC) a U 0 base
  rw [Nat.add_zero] at hshift
  rw [hshift, List.map_map]
  exact key

/-- **The marks of the segment of the core `i`, as a program**: the marks of its segment at the right lift of its site
and the twist `1`, from the index after the segments of the earlier cores. -/
def coreMarkAtProgram : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) (FoldDefs 1)
    (prodBitEncoding (prodBitEncoding NB (coreDataBits H)) (prodBitEncoding eE NB)) (foldDefsBits 1) :=
  let I := prodBitEncoding (prodBitEncoding NB (coreDataBits H)) (prodBitEncoding eE NB)
  let iP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) ℕ I NB := (projectFirst _ _).comp (projectFirst _ _)
  let xP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) (ℕ × ℕ × ℕ × H) I (coreDataBits H) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let ebP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) (E × ℕ) I (prodBitEncoding eE NB) := projectSecond _ _
  let eP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) E I eE := (projectFirst _ _).comp ebP
  let aP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp xP)
  let mP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) ℕ I NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp xP))
  let ρP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) H I (liftBits H) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp xP))
  let BaseP : Program ((ℕ × (ℕ × ℕ × ℕ × H)) × (E × ℕ)) ℕ I NB :=
    EvenProg.addP ((projectSecond _ _).comp ebP) (naturalListSum.comp (takeP iP
      ((coreLensProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC).comp ebP)))
  (coreMarkSegProgram eE eA toksP tagP startP offP inPtP outPtP islCP nb nP nC).comp
    ((eP.fanout (aP.fanout mP)).fanout ((ρP.fanout (constant _ (liftBits H) 1)).fanout BaseP))

/-- **The marks of the segments of the island cores visited by the walk, as a program**, in the order of their root
tokens, from the index read off the input. -/
def coreMarksProgram : Program (E × ℕ) (FoldDefs 1) (prodBitEncoding eE NB) (foldDefsBits 1) :=
  flatMapWithProgram (enumProgram ((coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀).comp (projectFirst _ _)))
    (coreMarkAtProgram eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC)

/-- **The program of the marks gives the blocks of the first arms of the composites of the visited cores with their
root tokens**: for every core of the walk from `(ρ₀, σ₀)`, the pairs `armPairsStd` from the first token of its enlarged
root and the index of its segment (`placeBase` from `β₀`). -/
theorem coreMarksProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (island : CExpr S → Bool) (leafL : ℕ → Bool) (e : E) (β₀ : ℕ) (c : CExpr S)
    (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g))
    (htok : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries (isLeafC leafL) e U (q + cl.tokens.length)
        (v + nVars cl)) :
    (coreMarksProgram eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC).run (e, β₀) =
      ((visitedCores inProgram outP carries island c ρ₀ σ₀).mapIdx fun i x =>
        (armPairsStd carries (isLeafC leafL) (coreWidth nb nP nC) x.2.1 (x.2.2.1,
          placeBase (coreSegLen carries (coreWidth nb nP nC) (isLeafC leafL))
            (visitedCores inProgram outP carries island c ρ₀ σ₀) β₀ i)).map (markOfPair fun t => t)).flatten := by
  have hlens := coreLensProgram_run eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC inProgram outP
    carries island leafL e β₀ c hlen Ht hcore htok
  simp only [coreMarksProgram, flatMapWithProgram_run, enumProgram_run, Program.comp_run, projectFirst_run]
  rw [coreDataProgram_run eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ inProgram outP carries island e c hlen Ht
    hcore, List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have hi : i < (visitedCores inProgram outP carries island c ρ₀ σ₀).length := by simpa using h₁
  simp only [List.getElem_map, List.getElem_mapIdx]
  obtain ⟨cl, q, v, hsub, hisl, ha, hU⟩ := visitedCores_place inProgram outP carries island (List.getElem_mem hi)
  have hT := htok cl _ q v hsub hisl
  rw [← ha] at hT
  simp only [coreMarkAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    EvenProg.addP_run, naturalListSum_run, takeP_run, hlens]
  rw [coreMarkSegProgram_run eE eA toksP tagP startP offP inPtP outPtP islCP nb nP nC inProgram outP carries leafL e _ _ _ _ _ _
    _ rfl (by rw [hlen]; exact subAt_tokens_le hU) hT]
  simp only [placeBase, List.map_take]

/-- The second entries of the marks with a first entry. -/
def markTok (b : ℕ) (d : FoldDef 1) : List ℕ :=
  match d.2 with
  | some r => if r.1 = b then [r.2.1] else []
  | none => []

/-- **The token marked with a block, as a program.** -/
def markTokProgram : Program (FoldDef 1 × (E × ℕ)) (List ℕ) (prodBitEncoding (foldDefBits 1) (prodBitEncoding eE NB))
    (listBitEncoding NB) :=
  EvenProg.optCaseE ((projectSecond _ _).comp (projectFirst _ _))
    (ifProgram (equal.comp (((projectFirst _ _).comp (projectFirst _ _)).fanout
        ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))))
      (EvenProg.singleProgram ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))))
      (constant _ _ []))
    (constant _ _ [])

omit [Group H] [Fintype H] in
/-- The mark token program computes the token. -/
@[simp] theorem markTokProgram_run (d : FoldDef 1) (e : E) (b : ℕ) :
    (markTokProgram eE).run (d, (e, b)) = markTok b d := by
  unfold markTokProgram markTok
  rw [EvenProg.optCaseE_run]
  simp only [Program.comp_run, projectFirst_run, projectSecond_run]
  cases d.2 with
  | none => rfl
  | some r =>
      simp only [ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, equal_run,
        EvenProg.singleProgram_run, constant_run]
      by_cases h : r.1 = b <;> simp [h]

/-- **The root token of the composite whose first arm has a block, as a program** (Lemma 14.36): the token marked
with the block among the marks of the segments of the visited cores from the index read by `β₀P`; `0` at the other
blocks. -/
def tokOfBlockGP (β₀P : Program E ℕ eE NB) : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB :=
  EvenProg.getDP (constant _ NB 0) (flatMapWithProgram
    ((coreMarksProgram eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC).comp
      ((projectFirst _ _).fanout (β₀P.comp (projectFirst _ _)))) (markTokProgram eE)) 0

omit [Group H] [Fintype H] in
/-- The flattened mark tokens at `b` are the second components of the pairs whose first component
    is `b`. -/
theorem flatMap_markTok (b : ℕ) (l : List (ℕ × ℕ)) :
    (l.map (markOfPair fun t => t)).flatMap (markTok b) = l.flatMap fun x => if x.1 = b then [x.2] else [] := by
  rw [List.flatMap_map]
  rfl

/-- **The root token of a composite called by the definitions of the segment of a visited core is read off the block
of its first arm** (Lemma 14.36): at the core `i` of the walk from `(ρ₀, σ₀)`, its segment placed at `placeBase … i`
from the index read by `β₀P`, at every composite `f ; g` read through its arms and called from the enlarged root at its
first token, the block of its first arm gives its root token. -/
theorem tokOfBlockGP_call {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (island : CExpr S → Bool) (leafL : ℕ → Bool) (β₀P : Program E ℕ eE NB) (e : E) (c : CExpr S)
    (hW : 1 ≤ coreWidth nb nP nC) (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g))
    (htok : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries (isLeafC leafL) e U (q + cl.tokens.length)
        (v + nVars cl)) (i : ℕ) (hi : i < (visitedCores inProgram outP carries island c ρ₀ σ₀).length)
    {off : ℕ} {ρ s : H} {f g : CExpr S} {q' off' : ℕ} {ρ' s' : H} {st' : ℕ}
    (hcall : SiteCall (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL)
      ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.1 ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1
      off ρ s (placeBase (coreSegLen carries (coreWidth nb nP nC) (isLeafC leafL))
        (visitedCores inProgram outP carries island c ρ₀ σ₀) (β₀P.run e) i) (.comp f g) q' off' ρ' s' st')
    (hni : (isLeafC leafL (.comp f g) || occReadNode carries f g) = false) :
    (tokOfBlockGP eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC β₀P).run
        (e, st' + coreWidth nb nP nC * evalVisits carries (isLeafC leafL) f - coreWidth nb nP nC) =
      rootAt q' (.comp f g) := by
  set W := coreWidth nb nP nC
  set L := visitedCores inProgram outP carries island c ρ₀ σ₀
  set Ls : List (List (ℕ × ℕ)) := L.mapIdx fun j x =>
    armPairsStd carries (isLeafC leafL) W x.2.1 (x.2.2.1, placeBase (coreSegLen carries W (isLeafC leafL)) L
      (β₀P.run e) j)
  have hmarks := coreMarksProgram_run eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC inProgram outP
    carries island leafL e (β₀P.run e) c hlen Ht hcore htok
  have hflat : (L.mapIdx fun j x => (armPairsStd carries (isLeafC leafL) W x.2.1 (x.2.2.1,
      placeBase (coreSegLen carries W (isLeafC leafL)) L (β₀P.run e) j)).map (markOfPair fun t => t)).flatten =
      Ls.flatten.map (markOfPair fun t => t) := by
    rw [List.map_flatten]
    congr 1
    apply List.ext_getElem (by simp [Ls])
    intro j h₁ h₂
    simp [Ls]
  have hnd : (Ls.flatten.map Prod.fst).Nodup := by
    refine nodup_flatten_ranges Ls (fun j => placeBase (coreSegLen carries W (isLeafC leafL)) L (β₀P.run e) j)
      (fun a b hab => ?_) (fun j hj x hx => ?_) (fun l hl => ?_)
    · simp only [placeBase]
      refine Nat.add_le_add_left ?_ _
      rw [← List.take_append_drop a (L.take b), List.take_take, Nat.min_eq_left hab, List.map_append,
        List.sum_append]
      exact Nat.le_add_right _ _
    · have hj' : j < L.length := by simpa [Ls] using hj
      simp only [Ls, List.getElem_mapIdx] at hx
      have hr := armPairsStd_range carries (isLeafC leafL) W hW _ _ x.1 (List.mem_map_of_mem hx)
      refine ⟨hr.1, ?_⟩
      have : placeBase (coreSegLen carries W (isLeafC leafL)) L (β₀P.run e) (j + 1) =
          placeBase (coreSegLen carries W (isLeafC leafL)) L (β₀P.run e) j + W * evalVisits carries (isLeafC leafL)
            L[j].2.1 := by
        simp only [placeBase, List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some,
          List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
          coreSegLen, Nat.add_assoc]
      rw [this]
      have := hr.2
      dsimp only at this
      omega
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      simp only [Ls, List.getElem_mapIdx]
      exact nodup_armPairsStd carries (isLeafC leafL) W hW _ _
  have hmem : (st' + W * evalVisits carries (isLeafC leafL) f - W, rootAt q' (.comp f g)) ∈ Ls.flatten := by
    refine List.mem_flatten.mpr ⟨Ls[i]'(by simpa [Ls] using hi), List.getElem_mem _, ?_⟩
    simp only [Ls, List.getElem_mapIdx]
    exact siteCall_mem_armPairsStd W inProgram outP carries (isLeafC leafL) hcall hni
  simp only [tokOfBlockGP, EvenProg.getDP_run, constant_run, flatMapWithProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, markTokProgram_run]
  rw [hmarks, hflat, flatMap_markTok, flatMap_fst_eq_of_nodup hnd hmem]
  rfl

end Programs

end SymPlGH.Evaluation.Odd.Record
