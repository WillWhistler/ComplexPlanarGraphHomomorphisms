module

public import SymPlGH.Paper.Section14PlusHiddenNameChains

/-!
# Two turn coordinates carried by one letter carry one name (Lemma 14.47: a letter and its dual have one name)

The read cup and the read cap of a letter carry two turn coordinates, at the letter and at its dual, and both are
carried by the one letter of the cup or the cap. When every letter is reached from the reader of at most one variable
of the text (one start per run), the chains of the two coordinates start at the same reader, and when the carrier is
reached from a letter of at most one dart, the name of the run at a coordinate is the slot of that variable moved along
any chain to the carrier (`plusHiddenName_eq_chain`). So the two coordinates carry the same name at every tuple
(`plusHiddenName_eq_of_carrier`): the two readers of the cup read one slot, and the read cup is not killed by them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.WalkTransport
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section VarLetters

variable {n : ℕ} {S : CouponSignature n}

/-- The letters of the readers of the variables stand at the leaves of the expression. -/
theorem varLetters_fst_range : ∀ (c : CExpr S) (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters c vb o →
    o ≤ x.1 ∧ x.1 < o + leafCount c
  | .comp f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      simp only [leafCount]
      rcases h with h | h
      · have := varLetters_fst_range f vb o x v h; omega
      · have := varLetters_fst_range g _ _ x v h; omega
  | .tensor f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      simp only [leafCount]
      rcases h with h | h
      · have := varLetters_fst_range f vb o x v h; omega
      · have := varLetters_fst_range g _ _ x v h; omega
  | .read _, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [leafCount]
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, -, rfl, -⟩ := h
      simp [leafCount]
  | .occ _, _, _, _, _, h => by simp [varLetters] at h
  | .identity _, _, _, _, _, h => by simp [varLetters] at h
  | .cup _, _, _, _, _, h => by simp [varLetters] at h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h
  | .table _ _ _, _, _, _, _, h => by simp [varLetters] at h

/-- **The letter of the reader of a variable names the variable.** -/
theorem varLetters_var_unique : ∀ (c : CExpr S) (vb o : ℕ) (x : ℕ × ℕ) (v v' : ℕ), (x, v) ∈ varLetters c vb o →
    (x, v') ∈ varLetters c vb o → v = v'
  | .comp f g, vb, o, x, v, v', h, h' => by
      simp only [varLetters, List.mem_append] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact varLetters_var_unique f vb o x v v' h h'
      · have := varLetters_fst_range f vb o x v h; have := varLetters_fst_range g _ _ x v' h'; omega
      · have := varLetters_fst_range g _ _ x v h; have := varLetters_fst_range f vb o x v' h'; omega
      · exact varLetters_var_unique g _ _ x v v' h h'
  | .tensor f g, vb, o, x, v, v', h, h' => by
      simp only [varLetters, List.mem_append] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact varLetters_var_unique f vb o x v v' h h'
      · have := varLetters_fst_range f vb o x v h; have := varLetters_fst_range g _ _ x v' h'; omega
      · have := varLetters_fst_range g _ _ x v h; have := varLetters_fst_range f vb o x v' h'; omega
      · exact varLetters_var_unique g _ _ x v v' h h'
  | .read _, vb, o, x, v, v', h, h' => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h h'
      rw [h.2, h'.2]
  | .select ls, vb, o, x, v, v', h, h' => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h h'
      obtain ⟨j, -, hx, hv⟩ := h
      obtain ⟨j', -, hx', hv'⟩ := h'
      have : j = j' := by
        have := congrArg Prod.snd (hx.trans hx'.symm)
        simp only at this
        omega
      subst this
      rw [← hv, ← hv']
  | .occ _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .identity _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .cup _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .cap _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .table _ _ _, _, _, _, _, _, h, _ => by simp [varLetters] at h

end VarLetters

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth
/-- The turn coordinates of the expansion. -/
local notation "𝐰𝐜" => wordCoords ws (plusX X R ex) (plusWp X R ex ws) c
/-- The move along a chain of letters of the text at a text tuple. -/
local notation "𝐂𝐓" => chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
  (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c
/-- The darts of the chains of letters of the text. -/
local notation "𝐨𝐤" => chainDartOK (fun _ => true) (plusX X R ex) ws (𝐜𝐮) (plusPasses ws) plusTabTurns c
/-- The moves of the darts of the chains of letters of the text at a text tuple. -/
local notation "𝐝𝐰" => chainDartW (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
  (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}


set_option maxHeartbeats 4000000 in
/-- **Two turn coordinates carried by one letter carry one name** (Lemma 14.47: a letter and its dual have one name):
let the turn coordinates `(wordCoords …)[m]` and `(wordCoords …)[m']`, each first at its place, have chains, and let
both be carried by the letter `x₁` and by no other letter; when every letter is reached from the reader of at most one
variable of the text (`hone`, one start per run) and `x₁` is reached from a letter of at most one dart at the tuple
`z`, the two coordinates carry the same name at `z`. -/
theorem plusHiddenName_eq_of_carrier (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X R ex) ws c) (hd : 0 < 𝐝) {m m' : ℕ}
    (hm : m < (𝐰𝐜).length) (hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m) (hmT : m < nTurns (plusX X R ex) ws (𝐜𝐮) c)
    (hm' : m' < (𝐰𝐜).length) (hfirst' : (𝐰𝐜).idxOf (𝐰𝐜)[m'] = m')
    (hmT' : m' < nTurns (plusX X R ex) ws (𝐜𝐮) c) {p p' : ℕ × List (FlowStep × Bool)}
    (hp : plusChainAt X R ex ws c m = some p) (hp' : plusChainAt X R ex ws c m' = some p') {x₁ : ℕ × ℕ}
    (hcar : ∀ x, (x, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 → x = x₁)
    (hcar' : ∀ x, (x, m') ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 → x = x₁)
    (hone : ∀ (x₀ x₀' : ℕ × ℕ) (v v' : ℕ) (s s' : List (FlowStep × Bool)), (x₀, v) ∈ varLetters c 0 0 →
      (x₀', v') ∈ varLetters c 0 0 → LetterChainOK ws (plusPasses ws) c x₀ s x₁ →
      LetterChainOK ws (plusPasses ws) c x₀' s' x₁ → x₀ = x₀')
    (z : 𝒵) {e : ℕ × ℕ} {s₀ : List (FlowStep × Bool)} (he : LetterChainOK ws (plusPasses ws) c e s₀ x₁)
    (hbase : ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 (List.ofFn (plusCodes ws hE z))) d₁ d₂) :
    plusHiddenName ws hE (plusDiscTurns ws hE) z (𝐰𝐜)[m] = plusHiddenName ws hE (plusDiscTurns ws hE) z (𝐰𝐜)[m'] := by
  obtain ⟨x₀, y₁, hv, hch, ht, H⟩ := plusHiddenName_eq_chain (hE := hE) hpass hd hm hfirst hmT hp
  obtain ⟨x₀', y₁', hv', hch', ht', H'⟩ := plusHiddenName_eq_chain (hE := hE) hpass hd hm' hfirst' hmT' hp'
  have e₁ : y₁ = x₁ := hcar y₁ ht
  have e₁' : y₁' = x₁ := hcar' y₁' ht'
  rw [e₁] at hch H
  rw [e₁'] at hch' H'
  have hxx := hone x₀ x₀' p.1 p'.1 p.2 p'.2 hv hv' hch hch'
  subst hxx
  have hvv := varLetters_var_unique c 0 0 x₀ p.1 p'.1 hv hv'
  rw [H p'.2 hch' e s₀ he z hbase, H' p'.2 hch' e s₀ he z hbase, hvv]

end SymPlGH.Paper.Section14Record
