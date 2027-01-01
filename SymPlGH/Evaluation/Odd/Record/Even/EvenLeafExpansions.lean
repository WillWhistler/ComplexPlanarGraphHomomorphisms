module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Even.Direct.ReadCap
public import SymPlGH.Even.Direct.Compile.CompileDatum

/-!
# Finitely many expansions of the leaf nodes

See Section 14.

The leaves of the probe evaluator are the leaf coupons and the enlarged leaves of the decoders (`isLeafC`). Over an
expansion with finitely many leaf entries and with caps of bounded size at the words of bounded length, their expansions
with tied leg words (`LeafTie`) at all word programs are finitely many (`finite_leafExpansions`).

The size of an expression (`Expr.exprSize`) counts its nodes and the letters of its identities; there are finitely many
expressions of bounded size (`finite_exprSize_le`). The expansion of a leaf coupon is a leaf entry. The expansion of an
enlarged decoder leaf has bounded size (`exprSize_decLeaf_le`): its outer identities and the identities around its cap
are bounded by the input of its leaf entry, and its decoder word, read by the identity after the decoder and, at one
length, by the cap, by the output of the occurrence, which the readers of the decoder and the identity of its leg make
up.
The read caps of the datum expansion have bounded size at the words of bounded length (`exists_exprSize_datumCap_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner (WordNode)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt castSource castTarget readsOn WordProgram Word
  Letter dualLetter wordCap readCap letterCapOf datumExpansion length_dualWord)

/-! ## The size of an expression -/

section Size

variable {n : ℕ} {S : CouponSignature n}

namespace Expr

/-- **The size of an expression**: its nodes and the letters of its identities. -/
def exprSize : ∀ {u v : List (Fin n)}, Expr S u v → ℕ
  | _, _, coupon _ => 1
  | _, _, id w => w.length + 1
  | _, _, read _ => 1
  | _, _, comp f g => exprSize f + exprSize g + 1
  | _, _, tensor f g => exprSize f + exprSize g + 1

/-- Every expression has size at least `1`. -/
theorem one_le_exprSize : ∀ {u v : List (Fin n)} (e : Expr S u v), 1 ≤ exprSize e
  | _, _, coupon _ => le_rfl
  | _, _, id _ => Nat.le_add_left 1 _
  | _, _, read _ => le_rfl
  | _, _, comp _ _ => Nat.le_add_left 1 _
  | _, _, tensor _ _ => Nat.le_add_left 1 _

end Expr

/-- Casting the source keeps the size. -/
theorem exprSize_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    Expr.exprSize (castSource h e) = Expr.exprSize e := by
  subst h
  rfl

/-- Casting the target keeps the size. -/
theorem exprSize_castTarget {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    Expr.exprSize (castTarget h e) = Expr.exprSize e := by
  subst h
  rfl

/-- The readers on a word `w` have expression size `2 |w| + 1`. -/
theorem exprSize_readsOn : ∀ w : List (Fin n), Expr.exprSize (readsOn (S := S) w) = 2 * w.length + 1
  | [] => rfl
  | a :: w => by
      have h := exprSize_readsOn w
      change Expr.exprSize (castSource _ (Expr.tensor (Expr.read (S := S) a) (readsOn w))) = _
      rw [exprSize_castSource]
      simp only [Expr.exprSize, List.length_cons]
      omega

/-- The composite of two expressions with their words, when the target of the first is the source of the second. -/
def compSigma (E₁ E₂ : Σ u v, OExpr S u v) : Option (Σ u v, OExpr S u v) :=
  if h : E₂.1 = E₁.2.1 then some ⟨E₁.1, E₂.2.1, Expr.comp E₁.2.2 (castSource h E₂.2.2)⟩ else none

/-- The tensor product of two expressions with their words. -/
def tensorSigma (E₁ E₂ : Σ u v, OExpr S u v) : Σ u v, OExpr S u v :=
  ⟨E₁.1 ++ E₂.1, E₁.2.1 ++ E₂.2.1, Expr.tensor E₁.2.2 E₂.2.2⟩

/-- **There are finitely many expressions of bounded size.** -/
theorem finite_exprSize_le : ∀ N : ℕ, {E : Σ u v, OExpr S u v | Expr.exprSize E.2.2 ≤ N}.Finite
  | 0 => Set.finite_empty.subset fun E hE => by
      have h₁ := Expr.one_le_exprSize E.2.2
      have h₂ : Expr.exprSize E.2.2 ≤ 0 := hE
      omega
  | N + 1 => by
      have ih := finite_exprSize_le N
      have h₁ := Set.finite_range fun k : Fin S.coupons => (⟨_, _, Expr.coupon k⟩ : Σ u v, OExpr S u v)
      have h₂ := (List.finite_length_le (Fin n) N).image fun w => (⟨w, w, Expr.id w⟩ : Σ u v, OExpr S u v)
      have h₃ := Set.finite_range fun a : Fin n => (⟨[a], [a], Expr.read a⟩ : Σ u v, OExpr S u v)
      have h₄ := (Set.Finite.image2 compSigma ih ih).preimage (Option.some_injective _).injOn
      have h₅ := Set.Finite.image2 tensorSigma ih ih
      refine ((((h₁.union h₂).union h₃).union h₄).union h₅).subset ?_
      rintro ⟨u, v, e⟩ hE
      change Expr.exprSize e ≤ N + 1 at hE
      cases e with
      | coupon k => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨k, rfl⟩)))
      | id w =>
          simp only [Expr.exprSize] at hE
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by show _ ≤ N; omega, rfl⟩)))
      | read a => exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
      | comp f g =>
          simp only [Expr.exprSize] at hE
          refine Or.inl (Or.inr ⟨⟨_, _, f⟩, ?_, ⟨_, _, g⟩, ?_, ?_⟩)
          · show Expr.exprSize f ≤ N
            omega
          · show Expr.exprSize g ≤ N
            omega
          · unfold compSigma
            exact dite_eq_left rfl
      | tensor f g =>
          simp only [Expr.exprSize] at hE
          refine Or.inr ⟨⟨_, _, f⟩, ?_, ⟨_, _, g⟩, ?_, rfl⟩
          · show Expr.exprSize f ≤ N
            omega
          · show Expr.exprSize g ≤ N
            omega

/-- **A finite set is enumerated by a finite family.** -/
theorem exists_fin_enum {α : Type} {s : Set α} (hs : s.Finite) :
    ∃ (m : ℕ) (E : Fin m → α), ∀ x ∈ s, ∃ i, E i = x := by
  have := hs.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  exact ⟨m, fun i => (e.symm i).1, fun x hx => ⟨e ⟨x, hx⟩, by simp⟩⟩

end Size

/-! ## The read caps -/

section Caps

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n)
  (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])

/-- **The cap of a word has bounded size at the words of bounded length**, when the caps of the letters have size
one. -/
theorem exists_exprSize_wordCap_le (hlc : ∀ a, Expr.exprSize (letterCap a) = 1) :
    ∀ N : ℕ, ∃ M : ℕ, ∀ w : Word, w.length ≤ N → Expr.exprSize (wordCap lo letterCap w) ≤ M
  | 0 => ⟨1, fun w hw => by
      obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
      exact (show Expr.exprSize (wordCap lo letterCap []) = 1 from rfl).le⟩
  | N + 1 => by
      obtain ⟨M, hM⟩ := exists_exprSize_wordCap_le hlc N
      refine ⟨M + 2 * N + 6, fun w hw => ?_⟩
      cases w with
      | nil =>
          have := hM [] (Nat.zero_le _)
          omega
      | cons a w =>
          have hw' : w.length ≤ N := by simp only [List.length_cons] at hw; omega
          have := hM w hw'
          simp only [wordCap, exprSize_castSource, Expr.exprSize, hlc, List.length_map, length_dualWord]
          omega

/-- **The read caps of the datum expansion have bounded size at the words of bounded length.** -/
theorem exists_exprSize_datumCap_le {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
    (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) (N : ℕ) :
    ∃ M : ℕ, ∀ (w : Word) (e : OExpr R.signature ((WordNode.dualWord w ++ w).map lo) []), w.length ≤ N →
      (datumExpansion lo hdual table).cap w = some e → Expr.exprSize e ≤ M := by
  obtain ⟨M, hM⟩ := exists_exprSize_wordCap_le lo (letterCapOf lo hdual)
    (fun a => by simp only [letterCapOf, exprSize_castTarget, exprSize_castSource, Expr.exprSize]) N
  refine ⟨M + 4 * N + 2, fun w e hw he => ?_⟩
  have he' : readCap lo (letterCapOf lo hdual) w = e := Option.some.inj he
  subst he'
  have := hM w hw
  simp only [readCap, Expr.exprSize, exprSize_readsOn, List.length_map, List.length_append, length_dualWord]
  omega

end Caps

/-! ## The expansions of the parts -/

section Parts

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}

/-- The size of the expansion of a composite. -/
theorem expandVars_comp_size {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.comp f g) = some (E, ps)) :
    ∃ (Ef : Σ u v, OExpr S u v) (pf : List ℕ) (Eg : Σ u v, OExpr S u v) (pg : List ℕ),
      CExpr.expandVars X ws f = some (Ef, pf) ∧ CExpr.expandVars X ws g = some (Eg, pg) ∧
        Eg.1.length = Ef.2.1.length ∧ E.1.length = Ef.1.length ∧ E.2.1.length = Eg.2.1.length ∧
          Expr.exprSize E.2.2 = Expr.exprSize Ef.2.2 + Expr.exprSize Eg.2.2 + 1 := by
  obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv h
  exact ⟨_, pf, _, pg, hf, hg, rfl, rfl, rfl, rfl⟩

/-- The size of the expansion of a tensor product. -/
theorem expandVars_tensor_size {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.tensor f g) = some (E, ps)) :
    ∃ (Ef : Σ u v, OExpr S u v) (pf : List ℕ) (Eg : Σ u v, OExpr S u v) (pg : List ℕ),
      CExpr.expandVars X ws f = some (Ef, pf) ∧ CExpr.expandVars X ws g = some (Eg, pg) ∧
        E.1.length = Ef.1.length + Eg.1.length ∧ E.2.1.length = Ef.2.1.length + Eg.2.1.length ∧
          Expr.exprSize E.2.2 = Expr.exprSize Ef.2.2 + Expr.exprSize Eg.2.2 + 1 := by
  obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv h
  exact ⟨_, pf, _, pg, hf, hg, List.length_append, List.length_append, rfl⟩

/-- The size of the expansion of an identity. -/
theorem expandVars_identity_size {w : ℕ × Bool} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.identity w) = some (E, ps)) :
    E.1.length = (portWordAt ws w).length ∧ E.2.1.length = (portWordAt ws w).length ∧
      Expr.exprSize E.2.2 = (portWordAt ws w).length + 1 := by
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  simp [Expr.exprSize]

/-- The size of the expansion of a selection. -/
theorem expandVars_select_size {ls : List (Fin n)} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.select ls) = some (E, ps)) :
    E.1.length = ls.length ∧ E.2.1.length = ls.length ∧ Expr.exprSize E.2.2 = 2 * ls.length + 1 := by
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨rfl, rfl, exprSize_readsOn ls⟩

/-- The size of the expansion of an occurrence. -/
theorem expandVars_occ_size {k : Fin S.coupons} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.occ k) = some (E, ps)) :
    E.1.length = (S.input k).length ∧ E.2.1.length = (S.output k).length ∧ Expr.exprSize E.2.2 = 1 := by
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- The size of the expansion of a cap. -/
theorem expandVars_cap_size {w : ℕ × Bool} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.cap w) = some (E, ps)) :
    ∃ e, X.cap (portWordAt ws w) = some e ∧ E.1.length = 2 * (portWordAt ws w).length ∧ E.2.1.length = 0 ∧
      Expr.exprSize E.2.2 = Expr.exprSize e := by
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, he, rfl, -⟩ := h
  refine ⟨e, he, ?_, rfl, rfl⟩
  simp only [List.length_map, List.length_append, length_dualWord]
  omega

/-- The size of the expansion of a table. -/
theorem expandVars_table_size {l : ℕ} {s t : ℕ × Bool} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.table l s t) = some (E, ps)) :
    ∃ e, X.table l (portWordAt ws s) (portWordAt ws t) = some e ∧ E = ⟨_, _, e⟩ ∧
      E.1.length = (portWordAt ws s).length ∧ Expr.exprSize E.2.2 = Expr.exprSize e := by
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, he, rfl, -⟩ := h
  exact ⟨e, he, rfl, List.length_map _, rfl⟩

end Parts

/-! ## The leaf nodes -/

section Leaves

variable {n : ℕ} {S : CouponSignature n}

/-- **A leaf node is a leaf coupon or an enlarged decoder leaf whose cap closes the leg after its decoder**, the
decoder read at its outputs but the last, beside the identity of its leg. -/
theorem isLeafC_cases {leafL : ℕ → Bool} {c : CExpr S} (h : isLeafC leafL c = true) :
    (∃ l s t, c = .table l s t ∧ leafL l = true) ∨
      ∃ (w₀ ds ds' i e w₁ s t r : ℕ × Bool) (ls₁ ls₂ : List (Fin n)) (k : Fin S.coupons) (l : ℕ),
        c = .comp (.tensor (.identity w₀) (.tensor (.comp (.tensor (.comp (.select ls₁) (.comp (.occ k)
          (.tensor (.select ls₂) (.identity r)))) (.identity ds)) (.tensor (.identity i) (.tensor (.cap ds')
          (.identity e)))) (.identity w₁))) (.table l s t) ∧ leafL l = true := by
  unfold isLeafC at h
  split at h
  · exact Or.inl ⟨_, _, _, rfl, h⟩
  · exact Or.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, h⟩
  · exact absurd h (by decide)

/-- **The expansion of an enlarged decoder leaf with tied leg words has bounded size** (Lemma 14.37): its outer
identities and the identities around its cap are bounded by the input of its leaf entry, its decoder word, read by the
identity after the decoder and, at one length, by the cap, by the output of the occurrence, which the readers of the
decoder and the identity of its leg make up. -/
theorem exprSize_decLeaf_le {X : CompressedExpansion S} {ws : WordProgram} {w₀ ds ds' i e w₁ s t r : ℕ × Bool}
    {ls₁ ls₂ : List (Fin n)} {k : Fin S.coupons} {l : ℕ} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (htie : (portWordAt ws ds').length = (portWordAt ws ds).length)
    (h : CExpr.expandVars X ws (.comp (.tensor (.identity w₀) (.tensor (.comp (.tensor (.comp (.select ls₁)
      (.comp (.occ k) (.tensor (.select ls₂) (.identity r)))) (.identity ds)) (.tensor (.identity i)
      (.tensor (.cap ds') (.identity e)))) (.identity w₁))) (.table l s t)) = some (E, ps)) :
    ∃ e₀, X.table l (portWordAt ws s) (portWordAt ws t) = some e₀ ∧ ∃ ec, X.cap (portWordAt ws ds') = some ec ∧
      (portWordAt ws ds').length ≤ (S.output k).length ∧
      Expr.exprSize E.2.2 ≤ Expr.exprSize e₀ + (portWordAt ws s).length + Expr.exprSize ec +
        2 * (S.input k).length + 3 * (S.output k).length + 19 := by
  obtain ⟨EA, _, ET, _, hA, hT, hAT, -, -, hs⟩ := expandVars_comp_size h
  obtain ⟨e₀, he₀, -, hT1, hT2⟩ := expandVars_table_size hT
  obtain ⟨EW₀, _, EBW, _, hW₀, hBW, -, hAt, hAs⟩ := expandVars_tensor_size hA
  obtain ⟨EB, _, EW₁, _, hB, hW₁, -, hBWt, hBWs⟩ := expandVars_tensor_size hBW
  obtain ⟨EB₁, _, EB₂, _, hB₁, hB₂, hB12, -, hBt, hBs⟩ := expandVars_comp_size hB
  obtain ⟨ED, _, EDS, _, hD, hDS, -, hB₁t, hB₁s⟩ := expandVars_tensor_size hB₁
  obtain ⟨ER₁, _, EKR, _, hR₁, hKR, hR₁KR, -, hDt, hDs⟩ := expandVars_comp_size hD
  obtain ⟨EK, _, ELG, _, hK, hLG, hKLG, hKR1, hKRt, hKRs⟩ := expandVars_comp_size hKR
  obtain ⟨ER₂, _, EG, _, hR₂, hG, hLG1, hLG2, hLGs⟩ := expandVars_tensor_size hLG
  obtain ⟨EI, _, ECE, _, hI, hCE, hB₂1, hB₂t, hB₂s⟩ := expandVars_tensor_size hB₂
  obtain ⟨EC, _, EE, _, hC, hE₀, hCE1, hCEt, hCEs⟩ := expandVars_tensor_size hCE
  obtain ⟨hW₀1, hW₀2, hW₀3⟩ := expandVars_identity_size hW₀
  obtain ⟨hW₁1, hW₁2, hW₁3⟩ := expandVars_identity_size hW₁
  obtain ⟨hDS1, hDS2, hDS3⟩ := expandVars_identity_size hDS
  obtain ⟨hI1, hI2, hI3⟩ := expandVars_identity_size hI
  obtain ⟨hE1, hE2, hE3⟩ := expandVars_identity_size hE₀
  obtain ⟨hG1, hG2, hG3⟩ := expandVars_identity_size hG
  obtain ⟨hR₁1, hR₁2, hR₁3⟩ := expandVars_select_size hR₁
  obtain ⟨hR₂1, hR₂2, hR₂3⟩ := expandVars_select_size hR₂
  obtain ⟨hK1, hK2, hK3⟩ := expandVars_occ_size hK
  obtain ⟨ec, hec, hC1, hC2, hC3⟩ := expandVars_cap_size hC
  have hds : (portWordAt ws ds').length ≤ (S.output k).length := by omega
  exact ⟨e₀, he₀, ec, hec, hds, by omega⟩

/-- **The expansions of the leaf nodes with tied leg words are finitely many** (Lemma 14.37), at all
word programs, over an expansion with finitely many leaf entries and with caps of bounded size at the words of bounded
length. -/
theorem finite_leafExpansions (X : CompressedExpansion S) (leafL : ℕ → Bool)
    (htab : {E : Σ u v, OExpr S u v | ∃ (l : ℕ) (us vs : Word) (e : OExpr S (us.map X.letterOf) (vs.map X.letterOf)),
      leafL l = true ∧ X.table l us vs = some e ∧ E = ⟨_, _, e⟩}.Finite)
    (hcap : ∀ N : ℕ, ∃ M : ℕ, ∀ (w : Word) (e : OExpr S ((WordNode.dualWord w ++ w).map X.letterOf) []),
      w.length ≤ N → X.cap w = some e → Expr.exprSize e ≤ M) :
    {E : Σ u v, OExpr S u v | ∃ (ws : WordProgram) (c : CExpr S) (ps : List ℕ), isLeafC leafL c = true ∧
      LeafTie ws c ∧ CExpr.expandVars X ws c = some (E, ps)}.Finite := by
  obtain ⟨NT, hNT⟩ := (htab.image fun E => Expr.exprSize E.2.2 + E.1.length).bddAbove
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℕ, ∀ k : Fin S.coupons, (S.input k).length ≤ Kc ∧ (S.output k).length ≤ Kc :=
    ⟨Finset.univ.sup fun k => (S.input k).length + (S.output k).length, fun k => by
      have : (S.input k).length + (S.output k).length ≤
          Finset.univ.sup fun k => (S.input k).length + (S.output k).length :=
        Finset.le_sup (f := fun k => (S.input k).length + (S.output k).length) (Finset.mem_univ k)
      constructor <;> omega⟩
  obtain ⟨CB, hCB⟩ := hcap Kc
  refine (htab.union (finite_exprSize_le (NT + CB + 5 * Kc + 19))).subset ?_
  rintro E ⟨ws, c, ps, hc, htie, hE⟩
  rcases isLeafC_cases hc with ⟨l, s, t, rfl, hl⟩ | ⟨w₀, ds, ds', i, e, w₁, s, t, r, ls₁, ls₂, k, l, rfl, hl⟩
  · obtain ⟨e₀, he₀, rfl, -, -⟩ := expandVars_table_size hE
    exact Or.inl ⟨l, _, _, e₀, hl, he₀, rfl⟩
  · obtain ⟨e₀, he₀, ec, hec, hds, hsize⟩ := exprSize_decLeaf_le htie hE
    have h₁ := mem_upperBounds.mp hNT _ ⟨⟨_, _, e₀⟩, ⟨l, _, _, e₀, hl, he₀, rfl⟩, rfl⟩
    have h₂ := hCB _ ec (hds.trans (hKc k).2) hec
    obtain ⟨h₃, h₄⟩ := hKc k
    simp only [List.length_map] at h₁
    refine Or.inr ?_
    show Expr.exprSize E.2.2 ≤ _
    omega

end Leaves

end SymPlGH.Evaluation.Odd.Record
