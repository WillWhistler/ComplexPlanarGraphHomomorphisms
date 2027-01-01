module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafExpansions
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLeafKey
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
/-!
# The shape keys of the leaves with an expansion

Lemma 14.37: the column of a leaf of the probe evaluator is read in a fixed
finite table at the shape key of the leaf. Over the leaves whose port words read letters of a finite set, when the leaf
entries of the expansion are finitely many, the shape keys of the leaves with an expansion are finitely many
(`finite_leafShapeKeysAt`), in particular over the word programs whose port words all read letters of the set
(`finite_leafShapeKeys`, through `portWords_mem`). A leaf coupon is keyed by its label and its port words, which are
the words of a leaf entry. An enlarged decoder leaf is keyed by its selections, its coupon, its label and the port
words of its word nodes, which the arities of its coupon and the input of its leaf entry bound (`decLeaf_lengths`).
The turn coordinates of a word node are read off its shape and its port words (`turnCoords_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion OExpr WordProgram Word Letter portWordAt)

/-- **The lists of bounded length over a finite set are finitely many.** -/
theorem finite_lists_mem {α : Type} {S : Set α} (hS : S.Finite) (n : ℕ) :
    {l : List α | l.length ≤ n ∧ ∀ a ∈ l, a ∈ S}.Finite := by
  have : Finite S := hS.to_subtype
  refine ((List.finite_length_le S n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hS'⟩
  exact ⟨l.pmap Subtype.mk hS', by simpa [List.length_pmap] using hl, by simp [List.map_pmap]⟩

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The enlarged decoder leaf with the addresses of its word nodes erased.** -/
def decZ (ls₁ ls₂ : List (Fin R.letters)) (k : Fin R.signature.coupons) (l : ℕ) : CExpr R.signature :=
  .comp (.tensor (.identity (0, false)) (.tensor (.comp (.tensor (.comp (.select ls₁) (.comp (.occ k)
    (.tensor (.select ls₂) (.identity (0, false))))) (.identity (0, false))) (.tensor (.identity (0, false))
    (.tensor (.cap (0, false)) (.identity (0, false))))) (.identity (0, false)))) (.table l (0, false) (0, false))

/-- **The words of an enlarged decoder leaf with an expansion are bounded** (Lemma 14.37): its leaf entry exists; the
selection before its coupon reads the input of the coupon, the selection after it and the identity of its leg read the
output; the identities around the cap after the decoder read the output again; and the outer identities lie in the
input of the leaf entry; the leg words are tied. -/
theorem decLeaf_lengths {X : CompressedExpansion R.signature} {ws : WordProgram} {w₀ ds ds' i e w₁ s t r : ℕ × Bool}
    {ls₁ ls₂ : List (Fin R.letters)} {k : Fin R.signature.coupons} {l : ℕ} {E : Σ u v, OExpr R.signature u v}
    {ps : List ℕ} (htie : (portWordAt ws ds').length = (portWordAt ws ds).length)
    (h : CExpr.expandVars X ws (.comp (.tensor (.identity w₀) (.tensor (.comp (.tensor (.comp (.select ls₁)
      (.comp (.occ k) (.tensor (.select ls₂) (.identity r)))) (.identity ds)) (.tensor (.identity i)
      (.tensor (.cap ds') (.identity e)))) (.identity w₁))) (.table l s t)) = some (E, ps)) :
    (X.table l (portWordAt ws s) (portWordAt ws t)).isSome ∧ ls₁.length = (R.signature.input k).length ∧
      ls₂.length + (portWordAt ws r).length = (R.signature.output k).length ∧
      (portWordAt ws i).length + (portWordAt ws ds).length + (portWordAt ws e).length =
        (R.signature.output k).length ∧
      (portWordAt ws w₀).length + (portWordAt ws w₁).length ≤ (portWordAt ws s).length := by
  obtain ⟨EA, _, ET, _, hA, hT, hAT, -, -, -⟩ := expandVars_comp_size h
  obtain ⟨e₀, he₀, -, hT1, -⟩ := expandVars_table_size hT
  obtain ⟨EW₀, _, EBW, _, hW₀, hBW, -, hA2, -⟩ := expandVars_tensor_size hA
  obtain ⟨EB, _, EW₁, _, hB, hW₁, -, hBW2, -⟩ := expandVars_tensor_size hBW
  obtain ⟨EB₁, _, EB₂, _, hB₁, hB₂, hB12, -, -, -⟩ := expandVars_comp_size hB
  obtain ⟨ED, _, EDS, _, hD, hDS, -, hB₁2, -⟩ := expandVars_tensor_size hB₁
  obtain ⟨ER₁, _, EKR, _, hR₁, hKR, hR₁KR, -, hDt, -⟩ := expandVars_comp_size hD
  obtain ⟨EK, _, ELG, _, hK, hLG, hKLG, hKR1, hKRt, -⟩ := expandVars_comp_size hKR
  obtain ⟨ER₂, _, EG, _, hR₂, hG, hLG1, hLG2, -⟩ := expandVars_tensor_size hLG
  obtain ⟨EI, _, ECE, _, hI, hCE, hB₂1, -, -⟩ := expandVars_tensor_size hB₂
  obtain ⟨EC, _, EE, _, hC, hE₀, hCE1, -, -⟩ := expandVars_tensor_size hCE
  obtain ⟨-, hW₀2, -⟩ := expandVars_identity_size hW₀
  obtain ⟨-, hW₁2, -⟩ := expandVars_identity_size hW₁
  obtain ⟨-, hDS2, -⟩ := expandVars_identity_size hDS
  obtain ⟨hI1, -, -⟩ := expandVars_identity_size hI
  obtain ⟨hE1, -, -⟩ := expandVars_identity_size hE₀
  obtain ⟨hG1, hG2, -⟩ := expandVars_identity_size hG
  obtain ⟨-, hR₁2, -⟩ := expandVars_select_size hR₁
  obtain ⟨hR₂1, hR₂2, -⟩ := expandVars_select_size hR₂
  obtain ⟨hK1, hK2, -⟩ := expandVars_occ_size hK
  obtain ⟨_, -, hC1, -, -⟩ := expandVars_cap_size hC
  exact ⟨by rw [he₀]; rfl, by omega, by omega, by omega, by omega⟩

/-- A bound of the arities of the coupons. -/
theorem exists_couponBound : ∃ Kc : ℕ, ∀ k : Fin R.signature.coupons, (R.signature.input k).length ≤ Kc ∧
    (R.signature.output k).length ≤ Kc :=
  ⟨Finset.univ.sup fun k => (R.signature.input k).length + (R.signature.output k).length, fun k => by
    have : (R.signature.input k).length + (R.signature.output k).length ≤
        Finset.univ.sup fun k => (R.signature.input k).length + (R.signature.output k).length :=
      Finset.le_sup (f := fun k => (R.signature.input k).length + (R.signature.output k).length) (Finset.mem_univ k)
    constructor <;> omega⟩

/-- **The bounds of a leaf with an expansion and tied leg words** (Lemma 14.37): its port words have at most `Bt + Kc`
letters, it has at most `2 (Bt + Kc) + 1` variables and `8` word nodes, and its output word has at most `Bt` letters,
where `Bt` bounds the words of the leaf entries and `Kc` the arities of the coupons. -/
theorem leaf_bounds {X : CompressedExpansion R.signature} {leafL : ℕ → Bool} {Bt Kc : ℕ}
    (hBt : ∀ (l : ℕ) (u v : Word), leafL l = true → (X.table l u v).isSome = true → u.length + v.length ≤ Bt)
    (hKc : ∀ k, (R.signature.input k).length ≤ Kc ∧ (R.signature.output k).length ≤ Kc)
    {ws : WordProgram} {c : CExpr R.signature} (hc : isLeafC leafL c = true) (htie : LeafTie ws c)
    {E : Σ u v, OExpr R.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps)) :
    (∀ p ∈ CExpr.portWords ws c, p.1.length ≤ Bt + Kc ∧ p.2.length ≤ Bt + Kc) ∧ nVars c ≤ 2 * (Bt + Kc) + 1 ∧
      nWord c ≤ 8 ∧ E.2.1.length ≤ Bt := by
  rcases isLeafC_cases hc with ⟨l, s, t, rfl, hl⟩ | ⟨w₀, ds, ds', i, e, w₁, s, t, r, ls₁, ls₂, k, l, rfl, hl⟩
  · obtain ⟨e₀, he₀, rfl, -, -⟩ := expandVars_table_size hE
    have hb := hBt l _ _ hl (by rw [he₀]; rfl)
    refine ⟨?_, by simp [nVars, CExpr.varKinds], by simp [nWord], ?_⟩
    · intro p hp
      simp only [CExpr.portWords, List.mem_singleton] at hp
      subst hp
      exact ⟨show (portWordAt ws s).length ≤ Bt + Kc by omega, show (portWordAt ws t).length ≤ Bt + Kc by omega⟩
    · simp only [List.length_map]
      omega
  · have htie' : (portWordAt ws ds').length = (portWordAt ws ds).length := htie
    obtain ⟨hs, h1, h2, h3, h4⟩ := decLeaf_lengths htie' hE
    have hb := hBt l _ _ hl hs
    obtain ⟨hk1, hk2⟩ := hKc k
    refine ⟨?_, ?_, by simp [nWord], ?_⟩
    · intro p hp
      simp only [CExpr.portWords, List.mem_append, List.mem_singleton, List.nil_append] at hp
      rcases hp with ((rfl | (((rfl | rfl) | rfl | rfl | rfl) | rfl)) | rfl)
      · exact ⟨show (portWordAt ws w₀).length ≤ Bt + Kc by omega, Nat.zero_le _⟩
      · exact ⟨show (portWordAt ws r).length ≤ Bt + Kc by omega, Nat.zero_le _⟩
      · exact ⟨show (portWordAt ws ds).length ≤ Bt + Kc by omega, Nat.zero_le _⟩
      · exact ⟨show (portWordAt ws i).length ≤ Bt + Kc by omega, Nat.zero_le _⟩
      · exact ⟨show (portWordAt ws ds').length ≤ Bt + Kc by omega, Nat.zero_le _⟩
      · exact ⟨show (portWordAt ws e).length ≤ Bt + Kc by omega, Nat.zero_le _⟩
      · exact ⟨show (portWordAt ws w₁).length ≤ Bt + Kc by omega, Nat.zero_le _⟩
      · exact ⟨show (portWordAt ws s).length ≤ Bt + Kc by omega, show (portWordAt ws t).length ≤ Bt + Kc by omega⟩
    · simp only [nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    · obtain ⟨EA, _, ET, _, -, hT, -, -, hout, -⟩ := expandVars_comp_size hE
      obtain ⟨e₀, -, rfl, -, -⟩ := expandVars_table_size hT
      simp only [List.length_map] at hout
      omega

/-- **The shape keys of the leaves with an expansion and tied leg words are finitely many** (Lemma 14.37): over
the leaves whose port words read letters of a finite set, when the leaf entries of the expansion are finitely many. -/
theorem finite_leafShapeKeysAt (X : CompressedExpansion R.signature) (leafL : ℕ → Bool) {L₀ : Set Letter}
    (hL₀ : L₀.Finite)
    (htab : {e : ℕ × Word × Word | leafL e.1 = true ∧ (X.table e.1 e.2.1 e.2.2).isSome}.Finite) :
    {key : List CToken × List (Word × Word) | ∃ (ws : WordProgram) (c : CExpr R.signature),
      (∀ p ∈ CExpr.portWords ws c, (∀ a ∈ p.1, a ∈ L₀) ∧ ∀ a ∈ p.2, a ∈ L₀) ∧ isLeafC leafL c = true ∧
        LeafTie ws c ∧ (CExpr.expandVars X ws c).isSome ∧ shapeKey ws c = key}.Finite := by
  obtain ⟨Bt, hBt⟩ := (htab.image fun e => e.2.1.length + e.2.2.length).bddAbove
  obtain ⟨Kc, hKc⟩ := exists_couponBound (R := R)
  set Tab := {e : ℕ × Word × Word | leafL e.1 = true ∧ (X.table e.1 e.2.1 e.2.2).isSome} with hTab
  set B := Bt + Kc with hB
  set Ws := {w : Word | w.length ≤ B ∧ ∀ a ∈ w, a ∈ L₀} with hWs
  have fWs : Ws.Finite := finite_lists_mem hL₀ B
  set T1 := (fun l => (CExpr.table l (0, false) (0, false) : CExpr R.signature)) '' (Prod.fst '' Tab) with hT1
  set T2 := (fun q : List (Fin R.letters) × List (Fin R.letters) × Fin R.signature.coupons × ℕ =>
    decZ q.1 q.2.1 q.2.2.1 q.2.2.2) '' ({ls | ls.length ≤ B} ×ˢ ({ls | ls.length ≤ B} ×ˢ
      (Set.univ ×ˢ (Prod.fst '' Tab)))) with hT2
  have fT1 : T1.Finite := (htab.image _).image _
  have fT2 : T2.Finite := ((List.finite_length_le _ B).prod ((List.finite_length_le _ B).prod
    (Set.finite_univ.prod (htab.image _)))).image _
  refine (((fT1.union fT2).image fun c => c.tokens.map CExpr.eraseTok).prod
    (finite_lists_mem (fWs.prod fWs) 8)).subset ?_
  have hnil : ([] : Word) ∈ Ws := ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
  have htabB : ∀ (l : ℕ) (u v : Word), leafL l = true → (X.table l u v).isSome = true →
      u.length + v.length ≤ Bt := fun l u v hl hs => mem_upperBounds.mp hBt _ ⟨(l, u, v), ⟨hl, hs⟩, rfl⟩
  have htok : ∀ c₁ c₂ : CExpr R.signature, CExpr.eraseAddr c₁ = CExpr.eraseAddr c₂ →
      c₁.tokens.map CExpr.eraseTok = c₂.tokens.map CExpr.eraseTok := fun c₁ c₂ h => by
    rw [← CExpr.tokens_eraseAddr, ← CExpr.tokens_eraseAddr, h]
  rintro key ⟨ws, c, hws, hc, htie, hE, rfl⟩
  rcases isLeafC_cases hc with ⟨l, s, t, rfl, hl⟩ | ⟨w₀, ds, ds', i, e, w₁, s, t, r, ls₁, ls₂, k, l, rfl, hl⟩
  · have hs : (X.table l (portWordAt ws s) (portWordAt ws t)).isSome = true := by
      simpa [CExpr.expandVars] using hE
    have hb := htabB l _ _ hl hs
    refine ⟨⟨_, Or.inl ⟨l, ⟨(l, portWordAt ws s, portWordAt ws t), ⟨hl, hs⟩, rfl⟩, rfl⟩, htok _ _ rfl⟩, ?_⟩
    refine ⟨by simp [shapeKey, CExpr.portWords], ?_⟩
    intro p hp
    have hlp := hws p hp
    simp only [shapeKey, CExpr.portWords, List.mem_singleton] at hp
    subst hp
    exact ⟨⟨by simp only; omega, hlp.1⟩, ⟨by simp only; omega, hlp.2⟩⟩
  · obtain ⟨⟨E, ps⟩, hEq⟩ := Option.isSome_iff_exists.mp hE
    have htie' : (portWordAt ws ds').length = (portWordAt ws ds).length := htie
    obtain ⟨hs, h1, h2, h3, h4⟩ := decLeaf_lengths htie' hEq
    have hb := htabB l _ _ hl hs
    obtain ⟨hk1, hk2⟩ := hKc k
    refine ⟨⟨decZ ls₁ ls₂ k l, Or.inr ⟨(ls₁, ls₂, k, l), ⟨by simp only [Set.mem_ofPred_eq]; omega,
      by simp only [Set.mem_ofPred_eq]; omega, Set.mem_univ _, (l, portWordAt ws s, portWordAt ws t), ⟨hl, hs⟩, rfl⟩,
        rfl⟩, htok _ _ rfl⟩, ?_⟩
    · refine ⟨by simp [shapeKey, CExpr.portWords], ?_⟩
      intro p hp
      have hlp := hws p hp
      simp only [shapeKey, CExpr.portWords, List.mem_append, List.mem_singleton, List.nil_append] at hp
      rcases hp with ((rfl | (((rfl | rfl) | rfl | rfl | rfl) | rfl)) | rfl)
      · exact ⟨⟨by simp only; omega, hlp.1⟩, hnil⟩
      · exact ⟨⟨by simp only; omega, hlp.1⟩, hnil⟩
      · exact ⟨⟨by simp only; omega, hlp.1⟩, hnil⟩
      · exact ⟨⟨by simp only; omega, hlp.1⟩, hnil⟩
      · exact ⟨⟨by simp only; omega, hlp.1⟩, hnil⟩
      · exact ⟨⟨by simp only; omega, hlp.1⟩, hnil⟩
      · exact ⟨⟨by simp only; omega, hlp.1⟩, hnil⟩
      · exact ⟨⟨by simp only; omega, hlp.1⟩, ⟨by simp only; omega, hlp.2⟩⟩

/-- **The keys of the leaves with an expansion lie in a fixed finite list, with bounded words, variables, word nodes
and output words** (Lemma 14.37): over the leaves whose port words read letters of a finite set,
when the leaf entries of the expansion are finitely many. These are the bounds of the table of the leaves. -/
theorem exists_leafKeysAt (X : CompressedExpansion R.signature) (leafL : ℕ → Bool) {L₀ : Set Letter}
    (hL₀ : L₀.Finite)
    (htab : {e : ℕ × Word × Word | leafL e.1 = true ∧ (X.table e.1 e.2.1 e.2.2).isSome}.Finite) :
    ∃ (KLF : List (List CToken × List (Word × Word))) (KW NV NW KO : ℕ), ∀ (ws : WordProgram) (c : CExpr R.signature),
      (∀ p ∈ CExpr.portWords ws c, (∀ a ∈ p.1, a ∈ L₀) ∧ ∀ a ∈ p.2, a ∈ L₀) → isLeafC leafL c = true →
        LeafTie ws c → ∀ (E : Σ u v, OExpr R.signature u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps) →
          shapeKey ws c ∈ KLF ∧ (∀ p ∈ CExpr.portWords ws c, p.1.length ≤ KW ∧ p.2.length ≤ KW) ∧ nVars c ≤ NV ∧
            nWord c ≤ NW ∧ E.2.1.length ≤ KO := by
  obtain ⟨Bt, hBt⟩ := (htab.image fun e => e.2.1.length + e.2.2.length).bddAbove
  obtain ⟨Kc, hKc⟩ := exists_couponBound (R := R)
  have htabB : ∀ (l : ℕ) (u v : Word), leafL l = true → (X.table l u v).isSome = true →
      u.length + v.length ≤ Bt := fun l u v hl hs => mem_upperBounds.mp hBt _ ⟨(l, u, v), ⟨hl, hs⟩, rfl⟩
  refine ⟨(finite_leafShapeKeysAt X leafL hL₀ htab).toFinset.toList, Bt + Kc, 2 * (Bt + Kc) + 1, 8, Bt,
    fun ws c hws hc htie E ps hE => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := leaf_bounds htabB hKc hc htie hE
  refine ⟨?_, h1, h2, h3, h4⟩
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  exact ⟨ws, c, hws, hc, htie, by rw [hE]; rfl, rfl⟩

section Coords

variable (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (SymPlGH.Record.Direct.dualLetter a)])
  (ws : WordProgram)

/-- At a table coupon the turn coordinates are the reader slots of its entry, none without an entry. -/
theorem turnCoords_table_eq (l : ℕ) (s t : ℕ × Bool) :
    turnCoords X letterCup ws (.table l s t) =
      ((X.table l (portWordAt ws s) (portWordAt ws t)).map fun e => readSlots e).getD [] := by
  rcases h : X.table l (portWordAt ws s) (portWordAt ws t) with _ | e <;> simp [turnCoords, h]

/-- At a cap the turn coordinates are the reader slots of its expansion, none without one. -/
theorem turnCoords_cap_eq (q : ℕ × Bool) :
    turnCoords X letterCup ws (.cap q) = ((X.cap (portWordAt ws q)).map fun e => readSlots e).getD [] := by
  rcases h : X.cap (portWordAt ws q) with _ | e <;> simp [turnCoords, h]

/-- **The turn coordinates of a word node are read off its shape and its port words**, over two word programs. -/
theorem turnCoords_congr₂ {ws₁ ws₂ : WordProgram} : ∀ a b : CExpr R.signature, IsWordNode a →
    CExpr.eraseAddr a = CExpr.eraseAddr b → CExpr.portWords ws₁ a = CExpr.portWords ws₂ b →
      turnCoords X letterCup ws₁ a = turnCoords X letterCup ws₂ b
  | .table l s t, b, _, h, hw => by
      cases b with
      | table l' s' t' =>
          simp only [CExpr.eraseAddr, CExpr.table.injEq] at h
          simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq, and_true] at hw
          obtain ⟨rfl, -, -⟩ := h
          obtain ⟨h1, h2⟩ := hw
          rw [turnCoords_table_eq, turnCoords_table_eq, h1, h2]
      | _ => simp [CExpr.eraseAddr] at h
  | .identity _, b, _, h, _ => by
      cases b <;> simp [CExpr.eraseAddr] at h
      rfl
  | .cup _, b, _, h, hw => by
      cases b <;> simp [CExpr.eraseAddr] at h
      simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq, and_true] at hw
      simp only [turnCoords]
      rw [hw]
  | .cap _, b, _, h, hw => by
      cases b <;> simp [CExpr.eraseAddr] at h
      simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq, and_true] at hw
      rw [turnCoords_cap_eq, turnCoords_cap_eq, hw]
  | .occ _, _, hw, _, _ => hw.elim
  | .read _, _, hw, _, _ => hw.elim
  | .select _, _, hw, _, _ => hw.elim
  | .comp _ _, _, hw, _, _ => hw.elim
  | .tensor _ _, _, hw, _, _ => hw.elim

end Coords

/-- **The entries of the local maps lie in a fixed finite list, with bounded words and reader slots** (Lemma 14.37):
when the entries at the labels of the local maps are finitely many. These are the bounds of the table of
the local maps. -/
theorem exists_localKeys (X : CompressedExpansion R.signature) (localL : ℕ → Bool)
    (htab : {e : ℕ × Word × Word | localL e.1 = true ∧ (X.table e.1 e.2.1 e.2.2).isSome}.Finite) :
    ∃ (KLE : List (ℕ × Word × Word)) (KW KT : ℕ),
      (∀ (l : ℕ) (u v : Word) (e : OExpr R.signature (u.map X.letterOf) (v.map X.letterOf)), localL l = true →
        X.table l u v = some e → (l, u, v) ∈ KLE ∧ (readSlots e).length ≤ KT) ∧
      ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW := by
  obtain ⟨KW, hKW⟩ := (htab.image fun e => e.2.1.length + e.2.2.length).bddAbove
  obtain ⟨KT, hKT⟩ := (htab.image fun e => ((X.table e.1 e.2.1 e.2.2).map fun e' => (readSlots e').length).getD 0)
    |>.bddAbove
  refine ⟨htab.toFinset.toList, KW, KT, fun l u v e hl he => ⟨?_, ?_⟩, fun k hk => ?_⟩
  · rw [Finset.mem_toList, Set.Finite.mem_toFinset]
    exact ⟨hl, by rw [he]; rfl⟩
  · have := mem_upperBounds.mp hKT _ ⟨(l, u, v), ⟨hl, by rw [he]; rfl⟩, rfl⟩
    simpa [he] using this
  · rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hk
    have : k.2.1.length + k.2.2.length ≤ KW := mem_upperBounds.mp hKW _ ⟨k, hk, rfl⟩
    exact ⟨by omega, by omega⟩

end SymPlGH.Evaluation.Odd.Record
