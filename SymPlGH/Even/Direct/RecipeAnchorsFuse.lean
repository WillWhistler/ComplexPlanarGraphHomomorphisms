module

public import SymPlGH.Even.Direct.RecipeAnchorsTransport

/-!
# The strands of the transports and normalizations of the fusion

Lemmas 14.20 and 14.23 (the normalization of the factors and the transport of the two
factors across a word) and Lemma 14.34.

The transport of a factor across a word (`ReplayTable.FoldedExtraction.tauOpt`) and of the two factors
(`ReplayTable.FoldedExtraction.pairTransE`) are fed, their strands from the source reach a start or the target, and the
places of their target after the word reach current arguments (`Expr.fedRecipe_pairTransE`,
`Expr.srcOKRecipe_pairTransE`, `Expr.argTargetsRecipe_pairTransE`): the old factors end at the current arguments of
their transports. The normalization of a list of factors (`ReplayTable.FoldedExtraction.vnormE`) is fed
(`Expr.fedRecipe_vnormE`): its splittings are adjoint products, occurrences whose outputs start the strands of the
listed factors, and its transports are fed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-! ## Identities of lists and the pair of transports -/

/-- Identity expressions are fed. -/
theorem fedRecipe_idsE (e₀ : ℕ) : ∀ as : List ℕ, FedRecipe ws listOne tsrc rail tl (idsE e₀ as)
  | [] => fedRecipe_identity e₀
  | a :: as => fedRecipe_tensor (fedRecipe_identity a) (fedRecipe_idsE e₀ as)

/-- Identity expressions have sources in order. -/
theorem srcOKRecipe_idsE (e₀ : ℕ) : ∀ as : List ℕ, SrcOKRecipe ws listOne tsrc rail tl (idsE e₀ as)
  | [] => srcOKRecipe_identity e₀
  | a :: as => srcOKRecipe_tensor (srcOKRecipe_identity a) (srcOKRecipe_idsE e₀ as)

/-- A transport argument stays one in a recipe containing all its triples. -/
theorem transportArg_of_sub {r r' : SymPlGH.Record.Direct.Expr} (h : ∀ c ∈ recipeTriples r, c ∈ recipeTriples r')
    {e : (ℕ × ℕ) × Bool} (he : TransportArg ws tl r e) : TransportArg ws tl r' e := by
  obtain ⟨c, hc, h1⟩ := he
  exact ⟨c, h c hc, h1⟩

/-- **The places of the target of a pair of transports after the word reach current arguments**: those of the second
transport directly, those of the identity of the second factor through the first transport. -/
theorem argTargets_pair {IB τA τB IA : SymPlGH.Record.Direct.Expr}
    (hnd : (Expr.comp (.tensor IB τA) (.tensor τB IA)).addresses.Nodup)
    (hTy : (Expr.comp (.tensor IB τA) (.tensor τB IA)).Typed ws) {n : ℕ}
    (hA : ArgTargets ws listOne tsrc tl τA n) (hB : ArgTargets ws listOne tsrc tl τB n) {w : ℕ}
    (hIA : IA = .identity w) (hlen : (srcEnds ws τB).length = (tgtEnds ws IB).length + n) :
    ArgTargets ws listOne tsrc tl (.comp (.tensor IB τA) (.tensor τB IA)) n := by
  subst hIA
  have hnf := (List.nodup_append.mp hnd).1
  have hnA := (List.nodup_append.mp hnf).2.1
  have hnB := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
  intro k t hk ht
  change (tgtEnds ws (Expr.tensor τB (.identity w)))[k]? = some t at ht
  by_cases hkb : k < (tgtEnds ws τB).length
  · rw [tgtEnds_tensor_get_left hkb] at ht
    obtain ⟨m, hm, hfree, hl⟩ := hB k t hk ht
    have hsub : ∀ c ∈ recipeTriples τB, c ∈ recipeTriples (Expr.comp (.tensor IB τA) (.tensor τB (.identity w))) :=
      fun c hc => sub_comp_right _ _ c (sub_tensor_left _ _ c hc)
    exact ⟨m, transportArg_of_sub hsub hm, by rw [joinPartner_lift_transportArg hnB hnd hsub hm, hfree],
      hl.tensor_left.comp_right hnd⟩
  · rw [Nat.not_lt] at hkb
    rw [tgtEnds_tensor_get_right hkb] at ht
    have hj : k - (tgtEnds ws τB).length < (ws.word w).length := by
      have := (List.getElem?_eq_some_iff.mp ht).1
      rw [length_tgtEnds (.identity w)] at this
      simpa [Expr.tgt] using this
    rw [tgtEnds_identity_get hj, Option.some.injEq] at ht
    subst ht
    set j := k - (tgtEnds ws τB).length with hjdef
    have hs : (srcEnds ws (Expr.tensor τB (.identity w)))[(srcEnds ws τB).length + j]? = some ((w, j), false) := by
      rw [srcEnds_tensor_get_right (by omega), show (srcEnds ws τB).length + j - (srcEnds ws τB).length = j by omega,
        srcEnds_identity_get hj]
    have hmid := length_mid (ws := ws) hTy
    have hidx : (srcEnds ws τB).length + j < (tgtEnds ws (Expr.tensor IB τA)).length := by
      rw [hmid, srcEnds_tensor, List.length_append, length_srcEnds (.identity w)]
      simp only [Expr.src]
      omega
    obtain ⟨t₁, ht₁⟩ : ∃ t₁, (tgtEnds ws (Expr.tensor IB τA))[(srcEnds ws τB).length + j]? = some t₁ :=
      ⟨_, List.getElem?_eq_getElem hidx⟩
    have ht₁' : (tgtEnds ws τA)[n + j]? = some t₁ := by
      rw [tgtEnds_tensor_get_right (by omega), show (srcEnds ws τB).length + j - (tgtEnds ws IB).length = n + j by
        omega] at ht₁
      exact ht₁
    obtain ⟨m, hm, hfree, hl⟩ := hA (n + j) t₁ (by omega) ht₁'
    have hmid' := endLinked_comp_mid' (listOne := listOne) (tsrc := tsrc) hnd ht₁ hs
    have hsub : ∀ c ∈ recipeTriples τA, c ∈ recipeTriples (Expr.comp (.tensor IB τA) (.tensor τB (.identity w))) :=
      fun c hc => sub_comp_left _ _ c (sub_tensor_right _ _ c hc)
    refine ⟨m, transportArg_of_sub hsub hm, by rw [joinPartner_lift_transportArg hnA hnd hsub hm, hfree], ?_⟩
    exact ((endLinked_flip ((w, j), true)).trans' hmid'.symm').trans' (hl.tensor_right hnf).comp_left

/-! ## The transports of the fusion -/

section Fuse

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {cross : List ℕ}

/-- **The bent transport of a factor across a word that is not empty, spelled.** -/
theorem tauOpt_some (x ω : ℕ) (hne : ws.word x ≠ []) :
    X.tauOpt F ws x (some ω) = tauSpell (F.letter (X.transported (ws.word x) (X.vacLetter ω)) true) x F.e₀
      (F.letter (X.vacLetter ω) false) (F.transCut x (X.vacLetter ω)) (F.transWord x (X.vacLetter ω))
      (F.letter (X.vacLetter ω) true) (F.letter (X.transported (ws.word x) (X.vacLetter ω)) false) x
      (F.letter (X.vacLetter ω) true) F.e₀ T.transportLabel := by
  rw [X.tauOpt_of_ne hne]
  rfl

variable {X}

/-- The words of the transport of a factor across the word at `x`. -/
theorem tauOpt_words (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {ω : ℕ}
    (hω : ω ∈ T.vacua s) (b : Bool) :
    ws.word (F.letter (X.transported (ws.word x) (X.vacLetter ω)) b) =
      [(X.transported (ws.word x) (X.vacLetter ω), b)] := by
  obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
  obtain ⟨hω', lω'⟩ := X.transportMem s ω hω (ws.word x) oldX basedX
  have := fits.letter s _ hω' b
  rwa [lω'] at this

variable (hl : listOne T.transportLabel = true)
  (htr : ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))

include hl htr in
/-- The optional transition at a crossing is fed. -/
theorem fedRecipe_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o) : FedRecipe ws listOne tsrc rail T.transportLabel (X.tauOpt F ws x o) := by
  cases o with
  | none => exact fedRecipe_identity x
  | some ω =>
    have hω := h ω rfl
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE]
      exact fedRecipe_identity _
    rw [tauOpt_some X x ω hE]
    exact fedRecipe_tauSpell (n := (ws.word x).length) (by rw [tauOpt_words fits hx hω]; rfl) rfl
      (by rw [fits.empty]; rfl) (by rw [fits.letter s ω hω]; rfl) (by rw [fits.transCut x hx s ω hω]; simp)
      (by rw [fits.transWord x hx s ω hω]; simp) (by rw [fits.letter s ω hω]; rfl)
      (by rw [tauOpt_words fits hx hω]; rfl) rfl (by rw [fits.letter s ω hω]; rfl) (by rw [fits.empty]; rfl) hl htr

include hl htr in
/-- The optional transition at a crossing has sources in order. -/
theorem srcOKRecipe_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o) : SrcOKRecipe ws listOne tsrc rail T.transportLabel (X.tauOpt F ws x o) := by
  cases o with
  | none => exact srcOKRecipe_identity x
  | some ω =>
    have hω := h ω rfl
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE]
      exact srcOKRecipe_identity _
    rw [tauOpt_some X x ω hE]
    exact srcOKRecipe_tauSpell (n := (ws.word x).length) (by rw [tauOpt_words fits hx hω]; rfl) rfl
      (by rw [fits.empty]; rfl) (by rw [fits.transCut x hx s ω hω]; simp) (by rw [fits.transWord x hx s ω hω]; simp)
      (by rw [tauOpt_words fits hx hω]; rfl) rfl hl htr

include hl htr in
/-- The optional transition at a nonempty crossing has its arguments at targets. -/
theorem argTargetsRecipe_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool}
    {o : Option ℕ} (h : T.FactorOK s o) (hne : ws.word x ≠ []) :
    ArgTargetsRecipe ws listOne tsrc T.transportLabel (X.tauOpt F ws x o) (ws.word x).length := by
  cases o with
  | none => exact argTargetsRecipe_identity x
  | some ω =>
    have hω := h ω rfl
    rw [tauOpt_some X x ω hne]
    exact argTargetsRecipe_tauSpell (by rw [tauOpt_words fits hx hω]; rfl) rfl (by rw [fits.empty]; rfl)
      (by rw [fits.letter s ω hω]; rfl) (by rw [fits.transCut x hx s ω hω]; simp)
      (by rw [fits.transWord x hx s ω hω]; simp) (by rw [fits.letter s ω hω]; rfl)
      (by rw [tauOpt_words fits hx hω]; rfl) rfl (by rw [fits.letter s ω hω]; rfl) (by rw [fits.empty]; rfl) hl htr

/-- The optional identity is fed. -/
theorem fedRecipe_idOpt (o : Option ℕ) : FedRecipe ws listOne tsrc rail tl (X.idOpt F o) := by
  cases o <;> exact fedRecipe_identity _

/-- The optional identity has sources in order. -/
theorem srcOKRecipe_idOpt (o : Option ℕ) : SrcOKRecipe ws listOne tsrc rail tl (X.idOpt F o) := by
  cases o <;> exact srcOKRecipe_identity _

include hl htr in
/-- **The transport of the two factors is fed.** -/
theorem fedRecipe_pairTransE (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {fb fa : Option ℕ}
    (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    FedRecipe ws listOne tsrc rail T.transportLabel (X.pairTransE F ws x fb fa) :=
  fedRecipe_comp (fedRecipe_tensor (fedRecipe_idOpt _) (fedRecipe_tauOpt hl htr fits hx ha))
    (fedRecipe_tensor (fedRecipe_tauOpt hl htr fits hx hb) (fedRecipe_idOpt _))

include hl htr in
/-- **The strands of the transport of the two factors from its source reach a start or its target.** -/
theorem srcOKRecipe_pairTransE (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {fb fa : Option ℕ}
    (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    SrcOKRecipe ws listOne tsrc rail T.transportLabel (X.pairTransE F ws x fb fa) :=
  srcOKRecipe_comp (srcOKRecipe_tensor (srcOKRecipe_idOpt _) (srcOKRecipe_tauOpt hl htr fits hx ha))
    (srcOKRecipe_tensor (srcOKRecipe_tauOpt hl htr fits hx hb) (srcOKRecipe_idOpt _))
    (fedRecipe_tensor (fedRecipe_idOpt _) (fedRecipe_tauOpt hl htr fits hx ha))

/-- The source of the transport of a factor: the word of the transported factor, then the word. -/
theorem src_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o) :
    ((X.tauOpt F ws x o).src ws).length =
      ((X.idOpt F (X.crossF (ws.word x) o)).tgt ws).length + (ws.word x).length := by
  cases o with
  | none =>
    simp [ReplayTable.FoldedExtraction.tauOpt, ReplayTable.FoldedExtraction.idOpt,
      ReplayTable.FoldedExtraction.crossF, Expr.src, Expr.tgt, fits.empty]
  | some ω =>
    have hω := h ω rfl
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE, hE, X.crossF_nil]
      simp [ReplayTable.FoldedExtraction.idOpt, Expr.src, Expr.tgt]
    obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
    obtain ⟨hω', lω'⟩ := X.transportMem s ω hω (ws.word x) oldX basedX
    rw [tauOpt_some X x ω hE]
    simp only [tauSpell, ReplayTable.FoldedExtraction.idOpt, X.crossF_of_ne hE, Option.map_some,
      Expr.src, Expr.tgt, List.length_append, tauOpt_words fits hx hω, fits.empty, fits.letter s _ hω']
    simp

include hl htr in
/-- **The places of the target of the transport of the two factors after the word reach current arguments**: the old
factors end at the current arguments of their transports. -/
theorem argTargetsRecipe_pairTransE (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross)
    {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) (hne : ws.word x ≠ []) :
    ArgTargetsRecipe ws listOne tsrc T.transportLabel (X.pairTransE F ws x fb fa) (ws.word x).length := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨L₁, L₂, rfl, hL₁, hL₂⟩ := wordsRel_comp hr
  obtain ⟨IB, τA, rfl, hIB, hτA⟩ := wordsRel_tensor hL₁
  obtain ⟨τB, IA, rfl, hτB, hIA⟩ := wordsRel_tensor hL₂
  have hnf := (List.nodup_append.mp hnd).1
  have hng := (List.nodup_append.mp hnd).2.1
  obtain ⟨w, rfl, -⟩ : ∃ w, IA = .identity w ∧ True := by
    cases fa with
    | none => obtain ⟨w, rfl, -⟩ := wordsRel_identity hIA; exact ⟨w, rfl, trivial⟩
    | some ω => obtain ⟨w, rfl, -⟩ := wordsRel_identity hIA; exact ⟨w, rfl, trivial⟩
  have hA := argTargetsRecipe_tauOpt hl htr fits hx ha hne ws' τA hτA (List.nodup_append.mp hnf).2.1 hT.1.2 hTy.1.2
    hC.1.2
  have hB := argTargetsRecipe_tauOpt hl htr fits hx hb hne ws' τB hτB (List.nodup_append.mp hng).1 hT.2.1 hTy.2.1.1
    hC.2.1
  refine argTargets_pair hnd hTy hA hB rfl ?_
  rw [length_srcEnds, length_tgtEnds, (wordsRel_src_tgt hτB).1, (wordsRel_src_tgt hIB).2]
  exact src_tauOpt fits hx hb

/-! ## The normalization of the factors -/

/-- **The splitting of a joined current is fed**: the adjoint product, an occurrence, starts the strands of both
currents and of the joined one. -/
theorem fedRecipe_currentSplitE {e₀ c s₁ pw l r lab : ℕ} (hlab : listOne lab = false) :
    FedRecipe ws listOne tsrc rail tl (ReplayTable.currentSplitE e₀ c s₁ pw l r lab) :=
  fedRecipe_comp (fedRecipe_tensor (fedRecipe_idsE _ _) (fedRecipe_coupon_occ hlab))
    (fedRecipe_tensor (fedRecipe_cap _) (fedRecipe_idsE _ _))

/-- Joining a vacuum is fed when product adjoints are not of list one. -/
theorem fedRecipe_vjoinE (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) (ω : ℕ) (o : Option ℕ) :
    FedRecipe ws listOne tsrc rail tl (X.vjoinE F ω o) := by
  cases o with
  | none => exact fedRecipe_idOpt (X := X) (some ω)
  | some ω₂ => exact fedRecipe_currentSplitE (hpa _ _)

include hl htr in
/-- Prepending a vacuum is fed when product adjoints are not of list one. -/
theorem fedRecipe_vprependE (fits : T.FuseFits X F ws cross) (hpa : ∀ L R, listOne (X.productAdjoint L R) = false)
    {o : Option ℕ} {s : Bool} {fb fa : Option ℕ} (ho : T.FactorOK s o) (hb : T.FactorOK true fb) :
    FedRecipe ws listOne tsrc rail T.transportLabel (X.vprependE F ws o s fb fa) := by
  cases o with
  | none => exact fedRecipe_tensor (fedRecipe_idOpt (X := X) fb) (fedRecipe_idOpt (X := X) fa)
  | some ω =>
    cases s with
    | true =>
      simp only [ReplayTable.FoldedExtraction.vprependE, ↓reduceIte]
      exact fedRecipe_tensor (fedRecipe_vjoinE hpa ω fb) (fedRecipe_idOpt _)
    | false =>
      simp only [ReplayTable.FoldedExtraction.vprependE, Bool.false_eq_true, ↓reduceIte]
      exact fedRecipe_comp (fedRecipe_tensor (fedRecipe_idOpt _) (fedRecipe_vjoinE hpa ω fa))
        (fedRecipe_tensor (fedRecipe_tauOpt hl htr fits (fits.crossLetter false ω (ho ω rfl)) hb) (fedRecipe_idOpt _))

include hl htr in
/-- **The normalization of a list of factors is fed** (Section 14): its splittings start the strands of the listed
factors, and the factors it carries across a current reach the current arguments of their transports. -/
theorem fedRecipe_vnormE (fits : T.FuseFits X F ws cross) (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) :
    ∀ fs : List (Option ℕ × Bool), ReplayTable.FoldedExtraction.FactorsOK T fs →
      FedRecipe ws listOne tsrc rail T.transportLabel (X.vnormE F ws fs)
  | [], _ => fedRecipe_identity _
  | (o, s) :: fs, h => by
    have hfs := X.factorOK_vnormF fits fs fun p hp => h p (List.mem_cons_of_mem _ hp)
    exact fedRecipe_comp (fedRecipe_vprependE hl htr fits hpa (h (o, s) List.mem_cons_self) hfs.1)
      (fedRecipe_tensor (fedRecipe_idOpt _)
        (fedRecipe_vnormE fits hpa fs fun p hp => h p (List.mem_cons_of_mem _ hp)))

end Fuse

end Expr

end SymPlGH.Record.Direct
