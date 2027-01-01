module

public import SymPlGH.Even.Direct.Compile.CompileCutCaps
public import SymPlGH.Even.Direct.Replay.ReplayCircleCuts

/-!
# The readers at the cuts of the circles inside the owners

Lemma 14.34 (every strand of the expansion has a chosen start, at
an end or at a cut of a circle, with a variable `x_τ`; the table is the sum over the start positions) and
Lemma 14.23 (a start reader is applied after the stored state, directly on the indicated letter).

A circle inside an owner is cut at its first read and read there; its cap is compiled with the read layers of its
cuts (`cutCap`, `translateRecipeCut`, `compressReplayC`).

The readers are identities, so the compiled expression keeps its value. A compressed expression denoting every function
another denotes (`CExpr.SameValue`) may replace it inside compositions and tensor products (`CExpr.SameValue.comp`,
`CExpr.SameValue.tensor`); the compiled cap with its read layers denotes the functions of the cap (`sameValue_cutCap`);
so the translation with compiled caps denotes the functions of the translation (`sameValue_translateRecipeCut`), every
node keeps the function it represents (`NodeRep.of_sameValue`), and the expansion of the compressed expression of a
terminal state with the readers at the cuts is closed, of value the product of the node scales times the value of the
state (`expand_compressReplayC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-! ## Expressions denoting the same functions -/

section SameValue

variable (dim : Fin n → ℕ) {K : Type} [CommRing K]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)
  (X : CompressedExpansion S) (ws : WordProgram)

/-- **`c'` denotes every function `c` denotes**, between the same words. -/
def CExpr.SameValue (c c' : CExpr S) : Prop :=
  ∀ (u v : List (Fin n)) (G : List ℕ → List ℕ → K), Denotes dim mat X ws c u v G → Denotes dim mat X ws c' u v G

/-- The function of an expanded expression on lists of indices: its value at the lists of its indices. -/
def valueFn {u v : List (Fin n)} (e : OExpr S u v) : List ℕ → List ℕ → K := fun o i =>
  ∑ y : WordIdx dim v, ∑ x : WordIdx dim u,
    if idxList dim v y = o ∧ idxList dim u x = i then SymPlGH.Evaluation.Odd.Record.Expr.value dim mat e y x else 0

/-- **An expanded expression represents its function on lists of indices.** -/
theorem mapRep_valueFn {u v : List (Fin n)} (e : OExpr S u v) : MapRep dim mat e (valueFn dim mat e) := by
  intro y x
  unfold valueFn
  have inner : ∀ y' : WordIdx dim v, (∑ x' : WordIdx dim u,
      if idxList dim v y' = idxList dim v y ∧ idxList dim u x' = idxList dim u x then
        SymPlGH.Evaluation.Odd.Record.Expr.value dim mat e y' x' else 0) =
      if y' = y then SymPlGH.Evaluation.Odd.Record.Expr.value dim mat e y x else 0 := by
    intro y'
    by_cases hy : y' = y
    · subst hy
      rw [Finset.sum_eq_single x (fun x' _ hx' => by simp [(idxList_eq_iff dim u x' x).not.mpr hx'])
        (fun h => absurd (Finset.mem_univ x) h)]
      simp
    · simp [(idxList_eq_iff dim v y' y).not.mpr hy, hy]
  rw [Finset.sum_congr rfl fun y' _ => inner y']
  simp

variable {dim mat X ws}

/-- **A sum against the identity on the indices of a word reads the function at the index.** -/
theorem lsum_mul_delta (u : List (Fin n)) (H : List ℕ → K) (x : WordIdx dim u) :
    lsum dim u (fun m => H m * if m = idxList dim u x then 1 else 0) = H (idxList dim u x) := by
  unfold lsum
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [(idxList_eq_iff dim u y x).not.mpr hy])
    (fun h => absurd (Finset.mem_univ x) h)]
  simp

/-- **A composite of two identities of one word is the identity.** -/
theorem denotes_comp_delta {c c' : CExpr S} {u : List (Fin n)}
    (h : Denotes dim mat X ws c u u fun o i => if o = i then 1 else 0)
    (h' : Denotes dim mat X ws c' u u fun o i => if o = i then 1 else 0) :
    Denotes dim mat X ws (.comp c c') u u fun o i => if o = i then 1 else 0 :=
  (denotes_comp h h').congr fun _ x => lsum_mul_delta u _ x

/-- **A tensor product of two identities is the identity.** -/
theorem denotes_tensor_delta {c c' : CExpr S} {u u' : List (Fin n)}
    (h : Denotes dim mat X ws c u u fun o i => if o = i then 1 else 0)
    (h' : Denotes dim mat X ws c' u' u' fun o i => if o = i then 1 else 0) :
    Denotes dim mat X ws (.tensor c c') (u ++ u') (u ++ u') fun o i => if o = i then 1 else 0 := by
  refine (denotes_tensor h h').congr fun y x => ?_
  have l1 := length_idxList dim u (appendEquiv dim u u' y).1
  have l2 := length_idxList dim u (appendEquiv dim u u' x).1
  rw [idxList_append dim u u' y, idxList_append dim u u' x]
  simp only [List.take_left' l1, List.take_left' l2, List.drop_left' l1, List.drop_left' l2]
  by_cases h1 : idxList dim u (appendEquiv dim u u' y).1 = idxList dim u (appendEquiv dim u u' x).1
  · rw [h1]
    by_cases h2 : idxList dim u' (appendEquiv dim u u' y).2 = idxList dim u' (appendEquiv dim u u' x).2
    · simp [h2]
    · have : ¬ (idxList dim u (appendEquiv dim u u' x).1 ++ idxList dim u' (appendEquiv dim u u' y).2 =
          idxList dim u (appendEquiv dim u u' x).1 ++ idxList dim u' (appendEquiv dim u u' x).2) :=
        fun e => h2 (List.append_cancel_left e)
      simp [h2, this]
  · have : ¬ (idxList dim u (appendEquiv dim u u' y).1 ++ idxList dim u' (appendEquiv dim u u' y).2 =
        idxList dim u (appendEquiv dim u u' x).1 ++ idxList dim u' (appendEquiv dim u u' x).2) :=
      fun e => h1 (List.append_inj e (by rw [l1, l2])).1
    simp [h1, this]

/-- **The reader of a cut letter is the identity** on the word it cuts. -/
theorem wdenotes_readPiece_cut {a : Fin n} {u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)} {W : Word}
    (hcut : ReadCutAt X ws a u W) :
    WDenotes dim mat X ws (readPiece a u) W W fun o i => if o = i then 1 else 0 := by
  obtain ⟨x, hx, rfl, hW⟩ := hcut
  have i2 : Denotes dim mat X ws (.identity u.2.1) [X.letterOf x] [X.letterOf x] fun o i => if o = i then 1 else 0 :=
    (denotes_identity (dim := dim) (mat := mat) (X := X) (ws := ws) u.2.1).cast (by rw [hx]; rfl) (by rw [hx]; rfl)
  have r := denotes_comp_delta i2 (denotes_read (dim := dim) (mat := mat) (X := X) (ws := ws) (X.letterOf x))
  have i1 := denotes_identity (dim := dim) (mat := mat) (X := X) (ws := ws) u.1
  have i3 := denotes_identity (dim := dim) (mat := mat) (X := X) (ws := ws) u.2.2
  have whole := denotes_tensor_delta i1 (denotes_tensor_delta r i3)
  refine whole.cast ?_ ?_ <;> rw [← hW] <;> simp

/-- **A read layer of a cut is the identity** on the input of the cap. -/
theorem wdenotes_cutLayer {a : Fin n} {A : ℕ} {t : ℕ × ℕ × ℕ}
    (hcut : ReadCutAt X ws a ((t.1, false), (t.2.1, false), (t.2.2, false)) (portWordAt ws (A, false))) :
    WDenotes dim mat X ws (cutLayer a A t) (WordNode.dualWord (portWordAt ws (A, false)) ++ portWordAt ws (A, false))
      (WordNode.dualWord (portWordAt ws (A, false)) ++ portWordAt ws (A, false)) fun o i => if o = i then 1 else 0 := by
  have i0 := denotes_identity (dim := dim) (mat := mat) (X := X) (ws := ws) (A, true)
  have whole := denotes_tensor_delta i0 (wdenotes_readPiece_cut hcut)
  refine whole.cast ?_ ?_ <;> simp [portWordAt]

/-! ### Replacing expressions denoting the same functions -/

/-- Every expression has the same value as itself. -/
theorem CExpr.SameValue.refl (c : CExpr S) : CExpr.SameValue dim mat X ws c c := fun _ _ _ h => h

/-- Having the same value is preserved by composition. -/
theorem CExpr.SameValue.comp {f f' g g' : CExpr S} (hf : CExpr.SameValue dim mat X ws f f')
    (hg : CExpr.SameValue dim mat X ws g g') : CExpr.SameValue dim mat X ws (.comp f g) (.comp f' g') := by
  rintro u w G ⟨E, ps, hE, rep⟩
  simp only [CExpr.expandVars] at hE
  split at hE
  · rename_i u₀ v₀ e pf v₁ w₀ e' pg hf₀ hg₀
    split_ifs at hE with hv
    subst hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨hE, -⟩ := hE
    cases hE
    have df := hf _ _ _ ⟨e, pf, hf₀, mapRep_valueFn dim mat e⟩
    have dg := hg _ _ _ ⟨e', pg, hg₀, mapRep_valueFn dim mat e'⟩
    exact (denotes_comp df dg).congr fun y x =>
      (mapRep_comp (mapRep_valueFn dim mat e) (mapRep_valueFn dim mat e') y x).symm.trans (rep y x)
  · simp at hE

/-- Having the same value is preserved by tensor products. -/
theorem CExpr.SameValue.tensor {f f' g g' : CExpr S} (hf : CExpr.SameValue dim mat X ws f f')
    (hg : CExpr.SameValue dim mat X ws g g') : CExpr.SameValue dim mat X ws (.tensor f g) (.tensor f' g') := by
  rintro u v G ⟨E, ps, hE, rep⟩
  simp only [CExpr.expandVars] at hE
  split at hE
  · rename_i u₀ v₀ e pf u₁ v₁ e' pg hf₀ hg₀
    simp only [Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨hE, -⟩ := hE
    cases hE
    have df := hf _ _ _ ⟨e, pf, hf₀, mapRep_valueFn dim mat e⟩
    have dg := hg _ _ _ ⟨e', pg, hg₀, mapRep_valueFn dim mat e'⟩
    exact (denotes_tensor df dg).congr fun y x =>
      (mapRep_tensor (mapRep_valueFn dim mat e) (mapRep_valueFn dim mat e') y x).symm.trans (rep y x)
  · simp at hE

/-- **The compiled cap with the read layers of its cuts denotes the functions of the cap**, when every cut cuts the
word of the cap at its letter. -/
theorem sameValue_cutCap (letter : ℕ × Bool → Fin n) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), (∀ t ∈ ts, ReadCutAt X ws (letter (t.2.1, false))
        ((t.1, false), (t.2.1, false), (t.2.2, false)) (portWordAt ws (A, false))) →
      CExpr.SameValue dim mat X ws (.cap (A, false)) (cutCap letter A ts)
  | [], _ => CExpr.SameValue.refl _
  | t :: ts, hts => by
    intro u v G hD
    have hrest := sameValue_cutCap letter A ts (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) u v G hD
    have hu : (WordNode.dualWord (portWordAt ws (A, false)) ++ portWordAt ws (A, false)).map X.letterOf = u := by
      obtain ⟨e, ps, he, -⟩ := hD
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at he
      obtain ⟨e0, -, he0⟩ := he
      exact congrArg (fun E : (Σ u v, OExpr S u v) × List ℕ => E.1.1) he0
    have hL : Denotes dim mat X ws (cutLayer (letter (t.2.1, false)) A t) u u fun o i => if o = i then 1 else 0 :=
      Denotes.cast (wdenotes_cutLayer (hts t List.mem_cons_self)) hu hu
    exact (denotes_comp hL hrest).congr fun y x => lsum_mul_delta u _ x

/-- **The translation with compiled caps denotes the functions of the translation**, when every compiled cap denotes
the functions of its cap. -/
theorem sameValue_translateRecipeCut (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr S) (capOf : ℕ → CExpr S) :
    ∀ r : SymPlGH.Record.Direct.Expr,
      (∀ w ∈ Expr.capAddrs r, CExpr.SameValue dim mat X ws (.cap (ra w, false)) (capOf w)) →
        CExpr.SameValue dim mat X ws (translateRecipeAt ra couponOf r) (translateRecipeCut ra couponOf capOf r)
  | .coupon _ _ _, _ => CExpr.SameValue.refl _
  | .identity _, _ => CExpr.SameValue.refl _
  | .cup _, _ => CExpr.SameValue.refl _
  | .cap w, h => h w (by simp [Expr.capAddrs])
  | .comp f g, h => CExpr.SameValue.comp
      (sameValue_translateRecipeCut ra couponOf capOf f fun w hw => h w (List.mem_append_left _ hw))
      (sameValue_translateRecipeCut ra couponOf capOf g fun w hw => h w (List.mem_append_right _ hw))
  | .tensor f g, h => CExpr.SameValue.tensor
      (sameValue_translateRecipeCut ra couponOf capOf f fun w hw => h w (List.mem_append_left _ hw))
      (sameValue_translateRecipeCut ra couponOf capOf g fun w hw => h w (List.mem_append_right _ hw))

variable {D : ℕ → ℕ} {addr : ℕ → ℕ}

/-- **An expression denoting the functions of a node expression represents the function of the node.** -/
theorem NodeRep.of_sameValue {row : List (ℕ × Bool)} {c c' : CExpr S} {V : (ℕ → List ℕ) → K}
    (h : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row c V)
    (hs : CExpr.SameValue dim mat X ws c c') :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row c' V := by
  obtain ⟨F, hF, hV⟩ := h
  exact ⟨F, hs _ _ _ hF, hV⟩

end SameValue

section Value

variable {K : Type} [Field K] [StarRing K] {dim : Fin n → ℕ}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K} {X : CompressedExpansion S}

/-- **The node expression with compiled caps denotes the functions of the node expression**, when every compiled cap of
an owner denotes the functions of its cap. -/
theorem sameValue_nodeExprC (ws : WordProgram) (NT : NodeTables S) (T : ReplayTable K) (ws₀ ws' : WordProgram)
    (addr ra : ℕ → ℕ) (capOf : ℕ → CExpr S) (v : MacroVertex)
    (hcap : ∀ r, v.1 = .inr r → ∀ w ∈ Expr.capAddrs r, CExpr.SameValue dim mat X ws (.cap (ra w, false)) (capOf w)) :
    CExpr.SameValue dim mat X ws (nodeExpr NT T ws₀ ws' addr ra v) (nodeExprC NT T ws₀ ws' addr ra capOf v) := by
  unfold nodeExprC
  split
  · exact CExpr.SameValue.refl _
  · rename_i r hr
    have e : nodeExpr NT T ws₀ ws' addr ra v = translateRecipeAt ra (couponExpr NT ws') r := by
      unfold nodeExpr
      rw [hr]
    rw [e]
    exact sameValue_translateRecipeCut ra (couponExpr NT ws') capOf r (hcap r hr)

/-- **The expansion of the compressed expression of a terminal state with the readers at the cuts is closed, of value
the product of the node scales times `Z_prog`** (Lemmas 14.23 and 14.34): as for the expression
without them (`expand_compressReplay`), when every compiled cap of an owner denotes the functions of its cap. -/
theorem expand_compressReplayC (T : ReplayTable K) (turns : GenuineTurns dim mat X T.alphabet.dim)
    (NT : NodeTables S) (islandScale : WordProgram → SymPlGH.Record.Direct.Expr → K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    {p : MacroState} (terminal : TerminalState T p)
    (hprog : ∀ e ∈ p.1.ribbonNames, addrOf p e < (progOf p).length ∧
      (eraseDecorated (progOf p)).word (addrOf p e) = macroWord p.1 e)
    (fit : ∀ e ∈ p.1.ribbonNames, ∀ b : Bool,
      Fits dim X.letterOf T.alphabet.dim (portWordAt (compressWords progOf addrOf p) (addrOf p e,b)))
    (reps : ∀ v ∈ p.1.2.2, NodeRep (dim := dim) (mat := mat) (X := X) (ws := compressWords progOf addrOf p)
      (D := T.alphabet.dim) (addr := addrOf p) v.2
      (nodeExpr NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) v)
      fun col => nodeScale T islandScale p.1.1 v * vertexTensor T.alphabet p.1.1 (macroWord p.1) col v)
    (hcap : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ Expr.capAddrs r,
      CExpr.SameValue dim mat X (compressWords progOf addrOf p) (.cap (raOf p w, false)) (capOf p w)) :
    ∃ ps, CExpr.expandVars X (compressWords progOf addrOf p) (compressReplayC X NT T progOf addrOf raOf capOf p) =
        some (⟨[],[],compileReplayC X NT T progOf addrOf raOf capOf p⟩,ps) ∧
      SymPlGH.Evaluation.Odd.Record.Expr.value dim mat (compileReplayC X NT T progOf addrOf raOf capOf p) () () =
        (p.1.2.2.map (nodeScale T islandScale p.1.1)).prod * stateDenote T.alphabet p := by
  have starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length := fun s hs =>
    (hprog s.1 (mem_drawingStarts.mp (labelStarts_mem hs)).1).1
  have inWord : ∀ s ∈ labelStarts p, s.2 < ((eraseDecorated (progOf p)).word (addrOf p s.1)).length := fun s hs => by
    rw [(hprog s.1 (mem_drawingStarts.mp (labelStarts_mem hs)).1).2]
    exact (mem_drawingStarts.mp (labelStarts_mem hs)).2
  have empty := compressWords_empty progOf addrOf p starts
  have hword : ∀ e ∈ p.1.ribbonNames, (compressWords progOf addrOf p).word (addrOf p e) = macroWord p.1 e :=
    fun e he => by rw [compressWords_word progOf addrOf p starts (hprog e he).1, (hprog e he).2]
  have reps' : ∀ v ∈ p.1.2.2, NodeRep (dim := dim) (mat := mat) (X := X) (ws := compressWords progOf addrOf p)
      (D := T.alphabet.dim) (addr := addrOf p) v.2 (nodeExprReadsC X NT T progOf addrOf raOf capOf p v)
      fun col => nodeScale T islandScale p.1.1 v * vertexTensor T.alphabet p.1.1 (macroWord p.1) col v := by
    intro v hv
    have rowFit : RowFits dim X (compressWords progOf addrOf p) T.alphabet.dim (addrOf p) v.2 := fun q hq =>
      ⟨fit _ (terminal.wellFormed.ports v hv q hq) _,fit _ (terminal.wellFormed.ports v hv q hq) _⟩
    refine nodeRep_withReads empty _ _ rowFit (startPieces progOf addrOf p) (fun st hst _ => ?_)
      ((reps v hv).of_sameValue (sameValue_nodeExprC _ NT T p.1.1 _ _ _ (capOf p) v (hcap v hv)))
    obtain ⟨x,hx,hw⟩ := startPieces_words progOf addrOf p starts inWord st hst
    exact readCutAt_of_cut X _ st.2 _ x hx hw _
  have d := closeNodes_drawing_at (e0 := (progOf p).length) T.alphabet turns terminal.wellFormed terminal.opposite
    terminal.plane.planar hword empty (nodeExprReadsC X NT T progOf addrOf raOf capOf p)
    (nodeScale T islandScale p.1.1) fit reps'
  obtain ⟨e,ps,he,value⟩ := d.closed
  have he' : CExpr.expandVars X (compressWords progOf addrOf p)
      (compressReplayC X NT T progOf addrOf raOf capOf p) = some (⟨[],[],e⟩,ps) := he
  have ce : compileReplayC X NT T progOf addrOf raOf capOf p = e := by
    unfold compileReplayC
    rw [he']
    rfl
  exact ⟨ps,by rw [he', ce],by rw [ce]; exact value⟩

end Value

end SymPlGH.Record.Direct
