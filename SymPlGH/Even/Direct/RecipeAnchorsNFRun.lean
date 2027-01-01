module

public import SymPlGH.Even.Direct.RecipeAnchorsNF
public import SymPlGH.Even.Direct.White.WhitePetalFuseSpec

/-!
# The anchored fused owner

Lemmas 14.20 and 14.23 (the fusion of a disk and the owner it writes), Lemma 14.34.

A node of the fusion is anchored (`ReplayTable.NFAnch`) when its ports lie on the ribbons of the disk, its factors are
of their shores, and its map is anchored with every occurrence reading the empty word. The nodes of the disk start
anchored (`ReplayTable.FoldedExtraction.NFAnch.init`): a coupon node is an occurrence on the empty word, a vacuum the
identity of its current, an owner its map with its vacuum coupons replaced by identities. The steps of the fusion keep
the anchoring (the rotation, the cap, the juxtaposition, the fusion of two nodes, the cap of a loop, the elimination and
the closing juxtaposition), so the owner the fusion writes, the map fed by the vacuum coupons of its factors, is
anchored and its occurrences read the empty word (`ReplayTable.FoldedExtraction.fusedOwner_anchored`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool}

/-! ## Occurrences on the empty word -/

/-- A composite of recipes without occurrences has none. -/
theorem occEmpty_comp {f g : SymPlGH.Record.Direct.Expr} (hf : OccEmpty ws listOne f) (hg : OccEmpty ws listOne g) :
    OccEmpty ws listOne (.comp f g) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hf c hc
  · exact hg c hc

/-- A tensor of recipes without occurrences has none. -/
theorem occEmpty_tensor {f g : SymPlGH.Record.Direct.Expr} (hf : OccEmpty ws listOne f)
    (hg : OccEmpty ws listOne g) : OccEmpty ws listOne (.tensor f g) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hf c hc
  · exact hg c hc

/-- A recipe without triples has no occurrences. -/
theorem occEmpty_of_nil {r : SymPlGH.Record.Direct.Expr} (h : recipeTriples r = []) : OccEmpty ws listOne r := by
  intro c hc
  rw [h] at hc
  exact absurd hc List.not_mem_nil

/-- A recipe whose tables are all of list one has no occurrences. -/
theorem occEmpty_of_tables {r : SymPlGH.Record.Direct.Expr} (h : ∀ c ∈ recipeTriples r, listOne c.1 = true) :
    OccEmpty ws listOne r := by
  intro c hc hl
  rw [h c hc] at hl
  exact absurd hl (by decide)

/-- A recipe whose triples are among those of one without occurrences has none. -/
theorem occEmpty_of_sub {r r' : SymPlGH.Record.Direct.Expr} (h : ∀ c ∈ recipeTriples r, c ∈ recipeTriples r')
    (hr : OccEmpty ws listOne r') : OccEmpty ws listOne r := fun c hc => hr c (h c hc)

/-- Identity expressions have no triples. -/
theorem triples_idsE (e₀ : ℕ) : ∀ as : List ℕ, recipeTriples (idsE e₀ as) = []
  | [] => rfl
  | _ :: as => by simp [idsE, recipeTriples, triples_idsE e₀ as]

/-- Identity expressions have no occurrences. -/
theorem occEmpty_idsE (e₀ : ℕ) : ∀ as : List ℕ, OccEmpty ws listOne (idsE e₀ as)
  | [] => occEmpty_of_nil rfl
  | _ :: as => occEmpty_tensor (occEmpty_of_nil rfl) (occEmpty_idsE e₀ as)

/-- An occurrence on a word of the program keeps its word when words are appended. -/
theorem OccEmpty.append {r : SymPlGH.Record.Direct.Expr} (h : OccEmpty ws listOne r) (hin : r.Within ws.length)
    (more : WordProgram) : OccEmpty (ws ++ more) listOne r := by
  intro c hc hl
  rw [WordProgram.word_append ws more (Expr.addresses_lt r hin c.2.1 (recipeTriples_addresses r c hc).1)]
  exact h c hc hl

end Expr

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **An anchored node of the fusion**: its ports on the ribbons `es`, its factors of their shores, its map anchored
with every occurrence reading the empty word. -/
def NFAnch (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
    (es : List ℕ) (x : List (ℕ × Bool) × NFPay K) : Prop :=
  (∀ q ∈ x.1, q.1 ∈ es) ∧ T.FactorOK true x.2.fb ∧ T.FactorOK false x.2.fa ∧
    Expr.AnchoredRecipe ws listOne tsrc rail T.transportLabel x.2.map ∧ Expr.OccEmpty ws listOne x.2.map

end ReplayTable

/-! ## The rotation past a port on the empty word -/

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-- **A genuine cup of the empty word is fed**: it has no place. -/
theorem fedRecipe_cup_nil {w : ℕ} (hw : ws.word w = []) : FedRecipe ws listOne tsrc rail tl (.cup w) := by
  intro ws' r' hr _ _ _ _
  obtain ⟨w', rfl, hw'⟩ := wordsRel_cup hr
  intro e he
  rcases he with he | he
  · exact absurd he (not_occIn_of_triples rfl e)
  · have hlt := (mem_tgtEnds_cup.mp he).2
    rw [hw', hw] at hlt
    exact absurd hlt (Nat.not_lt_zero _)

/-- **The rotation past a port on the empty word keeps a map anchored** (Lemmas 14.7, 14.20 and 14.23: the transport
across the empty word is the identity): the cup and the cap of the empty word carry no strand, and the fed transport of
the factors passes every strand of the map reaching a factor on to the source. -/
theorem anchoredRecipe_rotSpell_nil {Ius T' J Irs : SymPlGH.Record.Direct.Expr} {A1 A2 A3 A4 A5 A6 : ℕ}
    (hIus : FedRecipe ws listOne tsrc rail tl Ius) (hIrs : FedRecipe ws listOne tsrc rail tl Irs)
    (hIrsS : SrcOKRecipe ws listOne tsrc rail tl Irs) (hTf : FedRecipe ws listOne tsrc rail tl T')
    (hJ : AnchoredRecipe ws listOne tsrc rail tl J) (hA1 : ws.word A1 = []) :
    AnchoredRecipe ws listOne tsrc rail tl (rotSpell Ius T' J Irs A1 A2 A3 A4 A5 A6) :=
  anchoredRecipe_comp_src
    (anchoredRecipe_comp (fedRecipe_comp (fedRecipe_tensor hIus (fedRecipe_cup_nil hA1))
        (fedRecipe_tensor hTf (fedRecipe_identity A2)))
      (anchoredRecipe_tensor (fedRecipe_identity A3).anchored_recipe
        (anchoredRecipe_tensor hJ (fedRecipe_identity A4).anchored_recipe)))
    (anchoredRecipe_tensor (fedRecipe_cap A5).anchored_recipe
      (anchoredRecipe_tensor hIrs.anchored_recipe (fedRecipe_identity A6).anchored_recipe))
    (srcOKRecipe_tensor (srcOKRecipe_cap A5) (srcOKRecipe_tensor hIrsS (srcOKRecipe_identity A6)))

end Expr

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {F : FuseAddrs}
  {ws : WordProgram} {pa : ℕ × Bool → ℕ} {cross : List ℕ} {word : ℕ → Word} {es : List ℕ} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}

/-! ## The occurrences written by the fusion -/

/-- The triples of the optional transition are transports. -/
theorem triples_tauOpt (x : ℕ) : ∀ o : Option ℕ, ∀ c ∈ recipeTriples (X.tauOpt F ws x o), c.1 = T.transportLabel
  | none, c, hc => by simp [tauOpt, recipeTriples] at hc
  | some ω, c, hc => by
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE] at hc
      simp [recipeTriples] at hc
    rw [Expr.tauOpt_some X x ω hE] at hc
    simp only [Expr.tauSpell, recipeTriples, List.nil_append, List.append_nil, List.mem_singleton] at hc
    rw [hc]

/-- The optional identity has no triples. -/
theorem triples_idOpt (o : Option ℕ) : recipeTriples (X.idOpt F o) = [] := by
  cases o <;> rfl

/-- The pair transition has no occurrences when the transport is of list one. -/
theorem occEmpty_pairTransE (hl : listOne T.transportLabel = true) (x : ℕ) (fb fa : Option ℕ) :
    Expr.OccEmpty ws listOne (X.pairTransE F ws x fb fa) := by
  refine Expr.occEmpty_of_tables fun c hc => ?_
  simp only [pairTransE, recipeTriples, triples_idOpt, List.nil_append, List.append_nil, List.mem_append] at hc
  rcases hc with hc | hc
  · rw [triples_tauOpt x fa c hc]; exact hl
  · rw [triples_tauOpt x fb c hc]; exact hl

/-- The vacuum normal form has no occurrences when the transport is of list one. -/
theorem occEmpty_vnormE (fits : T.FuseFits X F ws cross) (hl : listOne T.transportLabel = true) :
    ∀ fs : List (Option ℕ × Bool), Expr.OccEmpty ws listOne (X.vnormE F ws fs)
  | [] => Expr.occEmpty_of_nil rfl
  | (o, s) :: fs => by
    have hrest := occEmpty_vnormE fits hl fs
    have hjoin : ∀ (ω : ℕ) (o' : Option ℕ), Expr.OccEmpty ws listOne (X.vjoinE F ω o') := by
      intro ω o'
      cases o' with
      | none => exact Expr.occEmpty_of_nil rfl
      | some ω₂ =>
        intro c hc _
        simp only [vjoinE, currentSplitE, bendE, recipeTriples, Expr.triples_idsE, List.nil_append,
          List.append_nil, List.mem_singleton] at hc
        rw [hc]
        exact fits.empty
    have htau : ∀ (x : ℕ) (o' : Option ℕ), Expr.OccEmpty ws listOne (X.tauOpt F ws x o') :=
      fun x o' => Expr.occEmpty_of_tables fun c hc => by rw [triples_tauOpt x o' c hc]; exact hl
    have hpre : Expr.OccEmpty ws listOne (X.vprependE F ws o s (X.vnormF F ws fs).1 (X.vnormF F ws fs).2) := by
      cases o with
      | none => exact Expr.occEmpty_of_nil (by simp [vprependE, recipeTriples, triples_idOpt])
      | some ω =>
        cases s with
        | true =>
          simp only [vprependE, ↓reduceIte]
          exact Expr.occEmpty_tensor (hjoin ω _) (Expr.occEmpty_of_nil (triples_idOpt _))
        | false =>
          simp only [vprependE, Bool.false_eq_true, ↓reduceIte]
          exact Expr.occEmpty_comp (Expr.occEmpty_tensor (Expr.occEmpty_of_nil (triples_idOpt _)) (hjoin ω _))
            (Expr.occEmpty_tensor (htau _ _) (Expr.occEmpty_of_nil (triples_idOpt _)))
    exact Expr.occEmpty_comp hpre (Expr.occEmpty_tensor (Expr.occEmpty_of_nil (triples_idOpt _)) hrest)

/-! ## The steps keep the anchoring -/

variable (hl : listOne T.transportLabel = true)
  (htr : ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))

include hl htr in
/-- **Rotating the first port of a node keeps it anchored** (Section 14). -/
theorem NFAnch.rot (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) {p : ℕ × Bool}
    {rest : List (ℕ × Bool)} {pay : NFPay K} (h : T.NFAnch ws listOne tsrc rail es (p :: rest, pay)) :
    T.NFAnch ws listOne tsrc rail es (rest ++ [p], X.rotPay F ws pa p rest pay) := by
  obtain ⟨hes, hb, ha, hJ, hJo⟩ := h
  dsimp only at hes hb ha hJ hJo
  have hp : p.1 ∈ es := hes p List.mem_cons_self
  have hx := pf.cross p.1 hp (!p.2)
  obtain ⟨oldX, basedX⟩ := fits.crossOld _ hx
  refine ⟨fun q hq => ?_, X.factorOK_crossF hb oldX basedX, X.factorOK_crossF ha oldX basedX, ?_, ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact hes q (List.mem_cons_of_mem _ hq)
    · rw [List.mem_singleton.mp hq]; exact hp
  · show Expr.AnchoredRecipe ws listOne tsrc rail T.transportLabel (rotPastE F.e₀ (pa p) (pa (p.1, !p.2)) _ _ _ _)
    rw [Expr.rotPastE_eq_rotSpell]
    by_cases hE : ws.word (pa (p.1, !p.2)) = []
    · exact Expr.anchoredRecipe_rotSpell_nil (Expr.fedRecipe_idsE _ _) (Expr.fedRecipe_idsE _ _)
        (Expr.srcOKRecipe_idsE _ _) (Expr.fedRecipe_pairTransE hl htr fits hx hb ha) hJ hE
    exact Expr.anchoredRecipe_rotSpell (Expr.fedRecipe_idsE _ _) (Expr.fedRecipe_idsE _ _) (Expr.srcOKRecipe_idsE _ _)
      (Expr.fedRecipe_pairTransE hl htr fits hx hb ha) (Expr.srcOKRecipe_pairTransE hl htr fits hx hb ha)
      (Expr.argTargetsRecipe_pairTransE hl htr fits hx hb ha hE) hJ hJo rfl
  · show Expr.OccEmpty ws listOne (rotPastE F.e₀ (pa p) (pa (p.1, !p.2)) _ _ _ _)
    rw [Expr.rotPastE_eq_rotSpell]
    exact Expr.occEmpty_comp (Expr.occEmpty_comp (Expr.occEmpty_comp
      (Expr.occEmpty_tensor (Expr.occEmpty_idsE _ _) (Expr.occEmpty_of_nil rfl))
      (Expr.occEmpty_tensor (occEmpty_pairTransE hl _ _ _) (Expr.occEmpty_of_nil rfl)))
      (Expr.occEmpty_tensor (Expr.occEmpty_of_nil rfl) (Expr.occEmpty_tensor hJo (Expr.occEmpty_of_nil rfl))))
      (Expr.occEmpty_tensor (Expr.occEmpty_of_nil rfl) (Expr.occEmpty_tensor (Expr.occEmpty_idsE _ _)
        (Expr.occEmpty_of_nil rfl)))

/-- **The cap of two adjacent ports keeps a node anchored.** -/
theorem NFAnch.cap {q' : ℕ × Bool} {L R row₀ row : List (ℕ × Bool)} {pay : NFPay K}
    (h : T.NFAnch ws listOne tsrc rail es (row₀, pay)) (hrow : ∀ q ∈ row, q.1 ∈ es) :
    T.NFAnch ws listOne tsrc rail es (row, capNFPay F pa q' L R pay) := by
  obtain ⟨-, hb, ha, hJ, hJo⟩ := h
  refine ⟨hrow, hb, ha, Expr.anchoredRecipe_capAtE hJ, ?_⟩
  show Expr.OccEmpty ws listOne (capAtE F.e₀ (pa q') (L.map pa) (R.map pa) pay.map)
  exact Expr.occEmpty_comp hJo (Expr.occEmpty_tensor (Expr.occEmpty_idsE _ _)
    (Expr.occEmpty_tensor (Expr.occEmpty_of_nil rfl) (Expr.occEmpty_idsE _ _)))

include hl htr in
/-- **The juxtaposition of two anchored nodes is anchored** (Section 14). -/
theorem NFAnch.tensor (fits : T.FuseFits X F ws cross) (hpa : ∀ L R, listOne (X.productAdjoint L R) = false)
    {x y : List (ℕ × Bool) × NFPay K} (hx : T.NFAnch ws listOne tsrc rail es x)
    (hy : T.NFAnch ws listOne tsrc rail es y) :
    T.NFAnch ws listOne tsrc rail es (x.1 ++ y.1, X.tensorPay F ws x.2 y.2) := by
  obtain ⟨hes₁, hb₁, ha₁, hJ₁, ho₁⟩ := hx
  obtain ⟨hes₂, hb₂, ha₂, hJ₂, ho₂⟩ := hy
  have hfs : FactorsOK T [(x.2.fb, true), (x.2.fa, false), (y.2.fb, true), (y.2.fa, false)] := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hb₁
    · exact ha₁
    · exact hb₂
    · exact ha₂
  have hnf := X.factorOK_vnormF fits _ hfs
  refine ⟨fun q hq => ?_, hnf.1, hnf.2, ?_, ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact hes₁ q hq
    · exact hes₂ q hq
  · exact Expr.anchoredRecipe_normTensor (Expr.fedRecipe_vnormE hl htr fits hpa _ hfs) hJ₁ hJ₂
  · exact Expr.occEmpty_comp (occEmpty_vnormE fits hl _) (Expr.occEmpty_tensor ho₁ ho₂)

include hl htr in
/-- Iterated rotation keeps a node anchored. -/
theorem NFAnch.rotK (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), T.NFAnch ws listOne tsrc rail es x →
      T.NFAnch ws listOne tsrc rail es (X.rotKNF F ws pa k x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (_ :: _, _), h => NFAnch.rotK fits pf k _ (NFAnch.rot hl htr fits pf h)

include hl htr in
/-- **The fusion of two anchored nodes along a ribbon is anchored** (Section 14). -/
theorem NFAnch.fuseNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) {p : ℕ × Bool} {x y : List (ℕ × Bool) × NFPay K}
    (hx : T.NFAnch ws listOne tsrc rail es x) (hy : T.NFAnch ws listOne tsrc rail es y) :
    T.NFAnch ws listOne tsrc rail es (X.fuseNF F ws pa p x y) := by
  have rx' := NFAnch.rotK hl htr fits pf (x.1.idxOf p) x hx
  have ry' := NFAnch.rotK hl htr fits pf (y.1.idxOf (Direct.mate p) + 1) y hy
  have rt := NFAnch.tensor hl htr fits hpa ry' rx'
  refine NFAnch.cap rt fun q hq => ?_
  rcases List.mem_append.mp hq with hq | hq
  · exact ry'.1 q (List.dropLast_subset _ hq)
  · exact rx'.1 q (List.tail_subset _ hq)

include hl htr in
/-- **The cap of a ribbon with adjacent ends at one anchored node keeps it anchored** (Section 14). -/
theorem NFAnch.capLoopNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) {p : ℕ × Bool}
    {x : List (ℕ × Bool) × NFPay K} (hx : T.NFAnch ws listOne tsrc rail es x) :
    T.NFAnch ws listOne tsrc rail es (X.capLoopNF F ws pa p x) := by
  have rx' := NFAnch.rotK hl htr fits pf (x.1.idxOf p) x hx
  exact NFAnch.cap rx' fun q hq => rx'.1 q (List.mem_of_mem_drop hq)

include hl htr in
/-- **One step of the fusion keeps every node anchored.** -/
theorem NFAnch.elimStep (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) {nodes : List (List (ℕ × Bool) × NFPay K)}
    (h : ∀ x ∈ nodes, T.NFAnch ws listOne tsrc rail es x) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, T.NFAnch ws listOne tsrc rail es x := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p, x, y, rest⟩ := q
    obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact NFAnch.fuseNF hl htr fits pf hpa (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p, x, rest⟩ := q
      obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact NFAnch.capLoopNF hl htr fits pf (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

include hl htr in
/-- Elimination keeps the nodes anchored. -/
theorem NFAnch.eliminate (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, T.NFAnch ws listOne tsrc rail es x) →
      ∀ x ∈ X.eliminateNF F ws pa k nodes, T.NFAnch ws listOne tsrc rail es x
  | 0, _, h => h
  | k + 1, _, h => NFAnch.eliminate fits pf hpa k _ (NFAnch.elimStep hl htr fits pf hpa h)

include hl htr in
/-- Closing the nodes keeps them anchored. -/
theorem NFAnch.closeNF (fits : T.FuseFits X F ws cross) (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) :
    ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, T.NFAnch ws listOne tsrc rail es x) →
      T.NFAnch ws listOne tsrc rail es (X.closeNF F ws nodes)
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, T.factorOK_none true, T.factorOK_none false,
      (Expr.fedRecipe_identity _).anchored_recipe, Expr.occEmpty_of_nil rfl⟩
  | x :: xs, h => NFAnch.tensor hl htr fits hpa (h x List.mem_cons_self)
      (NFAnch.closeNF fits hpa xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ## The start and the owner -/

/-- The left part of a factor split of an anchored recipe is anchored. -/
theorem anchoredRecipe_factorSplit_left {vb va J : SymPlGH.Record.Direct.Expr}
    (hvb : ∀ l x y, vb = .coupon l x y → listOne l = false ∧ l ≠ T.transportLabel ∧ ws.word x = [])
    (h : Expr.AnchoredRecipe ws listOne tsrc rail T.transportLabel (.comp (.tensor vb va) J)) :
    Expr.AnchoredRecipe ws listOne tsrc rail T.transportLabel (.comp (.tensor (factorSplit vb).2 va) J) := by
  cases vb with
  | coupon l x y =>
    obtain ⟨h1, h2, h3⟩ := hvb l x y rfl
    exact Expr.anchoredRecipe_replace h1 h2 h3 h
  | identity _ => exact h
  | cup _ => exact h
  | cap _ => exact h
  | comp _ _ => exact h
  | tensor _ _ => exact h

/-- The right part of a factor split of an anchored recipe is anchored. -/
theorem anchoredRecipe_factorSplit_right {vb va J : SymPlGH.Record.Direct.Expr}
    (hva : ∀ l x y, va = .coupon l x y → listOne l = false ∧ l ≠ T.transportLabel ∧ ws.word x = [])
    (h : Expr.AnchoredRecipe ws listOne tsrc rail T.transportLabel (.comp (.tensor vb va) J)) :
    Expr.AnchoredRecipe ws listOne tsrc rail T.transportLabel (.comp (.tensor vb (factorSplit va).2) J) := by
  cases va with
  | coupon l x y =>
    obtain ⟨h1, h2, h3⟩ := hva l x y rfl
    exact Expr.anchoredRecipe_replace_right h1 h2 h3 h
  | identity _ => exact h
  | cup _ => exact h
  | cap _ => exact h
  | comp _ _ => exact h
  | tensor _ _ => exact h

/-- The triples of a factor split are triples of the expression. -/
theorem triples_factorSplit (e : SymPlGH.Record.Direct.Expr) :
    ∀ c ∈ recipeTriples (factorSplit e).2, c ∈ recipeTriples e := by
  intro c hc
  cases e with
  | coupon l x y => simp [factorSplit, recipeTriples] at hc
  | identity _ => exact hc
  | cup _ => exact hc
  | cap _ => exact hc
  | comp _ _ => exact hc
  | tensor _ _ => exact hc

/-- A vacuum factor of an owner the fusion takes is an occurrence on the empty word. -/
theorem vacuumFactor_coupon (hl : listOne T.transportLabel = true) (hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = false)
    {s : Bool} {e : SymPlGH.Record.Direct.Expr} (he : T.OpenFactor ws s e)
    (typed : ∀ l x y, e = .coupon l x y → ws.word x = [] ∧ ws.word y = [(X.vacLetter l, true)]) :
    ∀ l x y, e = .coupon l x y → listOne l = false ∧ l ≠ T.transportLabel ∧ ws.word x = [] := by
  intro l x y rfl
  have hω : l ∈ T.vacua s := by
    rcases he with (⟨w, hw, -⟩ | ⟨l', hl', x', y', e'⟩) | ⟨w, hw⟩
    · exact absurd hw (by simp)
    · simp only [Expr.coupon.injEq] at e'
      rw [e'.1]
      exact hl'
    · exact absurd hw (by simp)
  have h1 := hvac s l hω
  exact ⟨h1, fun h => by rw [h, hl] at h1; exact absurd h1 (by decide), (typed l x y rfl).1⟩

include hl in
/-- **A node of the disk starts the fusion anchored** (Section 14): a coupon node an occurrence on the empty word, a
vacuum the identity of its current, an owner its map with its vacuum coupons replaced by the identities of their
words. -/
theorem NFAnch.init (fits : T.FuseFits X F ws cross) {rowAddr : ℕ → ℕ} {v : MacroVertex} {i : ℕ}
    (hv : X.FuseNode ws word v) (hports : ∀ q ∈ v.2, q.1 ∈ es) (hcoup : ∀ l, v.1 = .inl l → listOne l = false)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = false)
    (hown : ∀ recipe, v.1 = .inr recipe → Expr.AnchoredRecipe ws listOne tsrc rail T.transportLabel recipe ∧
      Expr.OccEmpty ws listOne recipe) :
    T.NFAnch ws listOne tsrc rail es (v.2, initPay T F pa rowAddr i v) := by
  obtain ⟨kind, ports⟩ := v
  rcases hv with ⟨l, hl', hnt, hnf, -⟩ | ⟨s, ω, r, hvr, hω, -⟩ | ⟨vb, va, J₀, hr, hb, ha, tb, ta, cb, ca, -⟩
  · simp only at hl'
    subst hl'
    have e : initPay T F pa rowAddr i (.inl l, ports) = ⟨.coupon l F.e₀ (rowAddr i), none, none, 1⟩ := by
      simp [initPay, hnt, hnf]
    rw [e]
    refine ⟨hports, T.factorOK_none true, T.factorOK_none false,
      (Expr.fedRecipe_coupon_occ (hcoup l rfl)).anchored_recipe, fun c hc _ => ?_⟩
    simp only [recipeTriples, List.mem_singleton] at hc
    rw [hc]
    exact fits.empty
  · simp only [Prod.mk.injEq] at hvr
    obtain ⟨rfl, rfl⟩ := hvr
    by_cases ht : ω ∈ T.vacua true
    · have e : initPay T F pa rowAddr i (.inl ω, [(r, false)]) = ⟨.identity (pa (r, false)), some ω, none, 1⟩ := by
        simp [initPay, ht]
      rw [e]
      exact ⟨hports, fun _ h => (Option.some.inj h) ▸ ht, T.factorOK_none false,
        (Expr.fedRecipe_identity _).anchored_recipe, Expr.occEmpty_of_nil rfl⟩
    · have hf : ω ∈ T.vacua false := by
        cases s
        · exact hω
        · exact absurd hω ht
      have e : initPay T F pa rowAddr i (.inl ω, [(r, false)]) = ⟨.identity (pa (r, false)), none, some ω, 1⟩ := by
        simp [initPay, ht, hf]
      rw [e]
      exact ⟨hports, T.factorOK_none true, fun _ h => (Option.some.inj h) ▸ hf,
        (Expr.fedRecipe_identity _).anchored_recipe, Expr.occEmpty_of_nil rfl⟩
  · simp only at hr
    subst hr
    have e : initPay T F pa rowAddr i (.inr (.comp (.tensor vb va) J₀), ports) =
        ⟨.comp (.tensor (factorSplit vb).2 (factorSplit va).2) J₀, (factorSplit vb).1, (factorSplit va).1, 1⟩ :=
      rfl
    rw [e]
    obtain ⟨hA, hO⟩ := hown _ rfl
    refine ⟨hports, (X.factorSplit_nfeeds hb tb cb).1, (X.factorSplit_nfeeds ha ta ca).1,
      anchoredRecipe_factorSplit_right (vacuumFactor_coupon hl hvac ha ta)
        (anchoredRecipe_factorSplit_left (vacuumFactor_coupon hl hvac hb tb) hA), ?_⟩
    refine Expr.occEmpty_of_sub (fun c hc => ?_) hO
    simp only [recipeTriples, List.mem_append] at hc ⊢
    rcases hc with (hc | hc) | hc
    · exact Or.inl (Or.inl (triples_factorSplit vb c hc))
    · exact Or.inl (Or.inr (triples_factorSplit va c hc))
    · exact Or.inr hc

/-- **The owner of an anchored node is anchored** (Section 14): the vacuum coupons of its factors,
occurrences on the empty
word, feed its map. -/
theorem NFAnch.ownerRecipe (fits : T.FuseFits X F ws cross) (hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = false)
    {x : List (ℕ × Bool) × NFPay K} (hx : T.NFAnch ws listOne tsrc rail es x) :
    Expr.AnchoredRecipe ws listOne tsrc rail T.transportLabel (X.ownerRecipe F x.2) ∧
      Expr.OccEmpty ws listOne (X.ownerRecipe F x.2) := by
  obtain ⟨-, hb, ha, hJ, hJo⟩ := hx
  have hv : ∀ (s : Bool) (o : Option ℕ), T.FactorOK s o →
      Expr.FedRecipe ws listOne tsrc rail T.transportLabel (X.vexprE F o) ∧
        Expr.OccEmpty ws listOne (X.vexprE F o) := by
    intro s o h
    cases o with
    | none => exact ⟨Expr.fedRecipe_identity _, Expr.occEmpty_of_nil rfl⟩
    | some ω =>
      refine ⟨Expr.fedRecipe_coupon_occ (hvac s ω (h ω rfl)), fun c hc _ => ?_⟩
      simp only [vexprE, recipeTriples, List.mem_singleton] at hc
      rw [hc]
      exact fits.empty
  exact ⟨Expr.anchoredRecipe_comp (Expr.fedRecipe_tensor (hv true _ hb).1 (hv false _ ha).1) hJ,
    Expr.occEmpty_comp (Expr.occEmpty_tensor (hv true _ hb).2 (hv false _ ha).2) hJo⟩

variable (X) in
include hl htr in
/-- **The owner the fusion writes is anchored and its occurrences read the empty word** (Section 14),
when the owners of the disk are, its coupon nodes are occurrences, the vacua and the adjoint products are occurrences,
and the transport continues every output letter but its new current from the input letter before it. -/
theorem fusedOwner_anchored (hpa : ∀ L R, listOne (X.productAdjoint L R) = false)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = false) {st : MacroState} (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) (wf : st.1.WellFormed) {Z : List MacroVertex} (hn : st.1.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd))
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e))
    (hcoup : ∀ v ∈ O, ∀ l, v.1 = .inl l → listOne l = false)
    (hown : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe →
      Expr.AnchoredRecipe st.1.1 listOne tsrc rail T.transportLabel recipe ∧ Expr.OccEmpty st.1.1 listOne recipe) :
    Expr.AnchoredRecipe (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc rail T.transportLabel
        (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2) ∧
      Expr.OccEmpty (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne
        (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2) := by
  obtain ⟨fits, pf, -⟩ := X.fuseWrite_reads st.1 O IO Bd wf hn in_names oldBased
  obtain ⟨kinds', inEs⟩ := X.fuseWrite_nodes st.1 O IO Bd wf hn kinds ports
  have hstart : ∀ x ∈ X.fuseStart st.1 O IO Bd,
      T.NFAnch (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc rail (IO ++ Bd.map Prod.fst) x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hx
    have hOi := List.getElem_mem hi
    have hOm : O[i] ∈ st.1.2.2 := hn.symm.subset (List.mem_append_left _ hOi)
    refine NFAnch.init hl fits (kinds' _ hOi) (inEs _ hOi) (hcoup _ hOi) hvac fun recipe hrec => ?_
    obtain ⟨hA, hO⟩ := hown _ hOi recipe hrec
    exact ⟨hA.append (wf.recipes _ hOm recipe hrec) _, hO.append (wf.recipes _ hOm recipe hrec) _⟩
  have helim := NFAnch.eliminate hl htr fits pf hpa IO.length (X.fuseStart st.1 O IO Bd) hstart
  have hclose := NFAnch.closeNF hl htr fits hpa _ helim
  have hnode : T.NFAnch (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc rail (IO ++ Bd.map Prod.fst)
      (X.fusedNode st.1 O IO Bd) := NFAnch.rotK hl htr fits pf _ _ hclose
  exact NFAnch.ownerRecipe fits hvac hnode

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
