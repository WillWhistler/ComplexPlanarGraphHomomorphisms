module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeMatch
public import SymPlGH.Even.Direct.RailCap
public import SymPlGH.Even.Direct.StripRead
public import SymPlGH.Paper.Section14RecordPlusEntryPrivateLedger

/-!
# Changing the caps of an expansion keeps the partial sums (Lemma 14.37)

Two compressed expansions differing only at their caps, whose caps of every word have the same value, expand every
compressed expression to expressions with the same words, the same number of variables and the same partial sums at
every right lift and every tuple (`liftEq_withCaps`): an expression is expanded alike at every leaf other than a cap;
a cap has no variable, and the partial sums of two unmarked expressions with the same value agree (`liftEq_nil`);
composites and tensor products pass the agreement on (`LiftEq.comp`, `LiftEq.tensor`). The cap of a word read off a
rail has the value of the genuine cap whatever the rail (`value_wordCapAt`), so the expansions with unread rail caps
on two rails have the same partial sums (`liftEq_datumExpansionAt_rail`). Where the record of the expansion is the
root reading of the lifted terms at one right lift, the alternatives of a conversion of the tuples through a private
expression pass from an expansion to the expansion with other caps of the same values (`privateAlternatives_withCaps`):
the marginals of the private expression at the two expansions agree, its positions keeping their order and number.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct SymPlGH
open scoped BigOperators Kronecker

section Value

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {dim : Fin n → ℕ}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}

/-- **The cap of a word read off any rail has the value of the genuine cap**: the reader layer of a read cap has the
value `1`. -/
theorem value_wordCapAt (lo : Letter → Fin n) (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])
    (rail : Letter → Bool) (w : Word) :
    Expr.value dim mat (wordCapAt lo letterCap rail w) = Expr.value dim mat (wordCap lo letterCap w) := by
  unfold wordCapAt
  split_ifs
  · rfl
  · unfold readCap
    simp only [Expr.value]
    rw [SymPlGH.Record.Direct.value_readsOn_one, Matrix.mul_one]

end Value

section Caps

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

/-- **Two expansions differing only at caps of the same values have the same partial sums** at every compressed
expression: where the first expands, the second expands with the same words and the same number of variables, and the
two expansions marked at their variables agree at every tuple. -/
theorem liftEq_withCaps (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (X : CompressedExpansion S) (cap' : (w : Word) → Option (OExpr S ((NativeOwner.WordNode.dualWord w ++ w).map
      X.letterOf) []))
    (hcap : ∀ w e, X.cap w = some e → ∃ e', cap' w = some e' ∧ Expr.value dim mat e' = Expr.value dim mat e)
    (ws : WordProgram) :
    ∀ (c : CExpr S) {u v : List (Fin n)} (E : OExpr S u v) (ps : List ℕ),
      CExpr.expandVars X ws c = some (⟨u, v, E⟩, ps) →
      ∃ (E' : OExpr S u v) (ps' : List ℕ), CExpr.expandVars { X with cap := cap' } ws c = some (⟨u, v, E'⟩, ps') ∧
        ps'.length = ps.length ∧ ∀ y : List (Fin d), y.length = ps.length →
          LiftEq A dim σ P mat Pi readers Θ code hr E ps y E' ps' y
  | .occ _, _, _, E, ps, h => ⟨E, ps, h, rfl, fun y _ => LiftEq.refl _ _ _⟩
  | .read _, _, _, E, ps, h => ⟨E, ps, h, rfl, fun y _ => LiftEq.refl _ _ _⟩
  | .table _ _ _, _, _, E, ps, h => ⟨E, ps, h, rfl, fun y _ => LiftEq.refl _ _ _⟩
  | .identity _, _, _, E, ps, h => ⟨E, ps, h, rfl, fun y _ => LiftEq.refl _ _ _⟩
  | .cup _, _, _, E, ps, h => ⟨E, ps, h, rfl, fun y _ => LiftEq.refl _ _ _⟩
  | .select _, _, _, E, ps, h => ⟨E, ps, h, rfl, fun y _ => LiftEq.refl _ _ _⟩
  | .cap q, u, v, E, ps, h => by
      simp only [CExpr.expandVars] at h
      obtain ⟨e, he, hEq⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨hE, rfl⟩ := hEq
      cases hE
      obtain ⟨e', he', hv⟩ := hcap _ e he
      refine ⟨e', [], ?_, rfl, fun y hy => ?_⟩
      · simp only [CExpr.expandVars, he', Option.map_some]
      · rw [List.length_eq_zero_iff.mp hy]
        exact liftEq_nil complete readers_complete _ _ hv.symm
  | .comp f g, u, w, E, ps, h => by
      obtain ⟨u₀, v, w₀, e, e', pf, pg, hef, heg, hEq, rfl⟩ := expandVars_comp_inv h
      cases hEq
      obtain ⟨ef', pf', hef', hlf, Hf⟩ := liftEq_withCaps complete readers_complete X cap' hcap ws f e pf hef
      obtain ⟨eg', pg', heg', hlg, Hg⟩ := liftEq_withCaps complete readers_complete X cap' hcap ws g e' pg heg
      have hsf := (CExpr.expandVars_spec X ws _ hef).2
      have hsf' := (CExpr.expandVars_spec { X with cap := cap' } ws _ hef').2
      refine ⟨_, _, expandVars_comp_eq hef' heg', by simp [hlf, hlg], fun y hy => ?_⟩
      obtain ⟨yf, yg, rfl, hyf⟩ : ∃ yf yg, y = yf ++ yg ∧ yf.length = pf.length :=
        ⟨y.take pf.length, y.drop pf.length, (List.take_append_drop _ _).symm, by
          simp only [List.length_take]
          simp only [List.length_append, List.length_map] at hy
          omega⟩
      have hyg : yg.length = pg.length := by
        simp only [List.length_append, List.length_map] at hy
        omega
      exact LiftEq.comp complete hsf hsf' hyf (hyf.trans hlf.symm) (Hf yf hyf) (Hg yg hyg)
  | .tensor f g, u, w, E, ps, h => by
      obtain ⟨u₀, v₀, u₁, v₁, e, e', pf, pg, hef, heg, hEq, rfl⟩ := expandVars_tensor_inv h
      cases hEq
      obtain ⟨ef', pf', hef', hlf, Hf⟩ := liftEq_withCaps complete readers_complete X cap' hcap ws f e pf hef
      obtain ⟨eg', pg', heg', hlg, Hg⟩ := liftEq_withCaps complete readers_complete X cap' hcap ws g e' pg heg
      have hsf := (CExpr.expandVars_spec X ws _ hef).2
      have hsf' := (CExpr.expandVars_spec { X with cap := cap' } ws _ hef').2
      refine ⟨_, _, expandVars_tensor_eq hef' heg', by simp [hlf, hlg], fun y hy => ?_⟩
      obtain ⟨yf, yg, rfl, hyf⟩ : ∃ yf yg, y = yf ++ yg ∧ yf.length = pf.length :=
        ⟨y.take pf.length, y.drop pf.length, (List.take_append_drop _ _).symm, by
          simp only [List.length_take]
          simp only [List.length_append, List.length_map] at hy
          omega⟩
      have hyg : yg.length = pg.length := by
        simp only [List.length_append, List.length_map] at hy
        omega
      exact LiftEq.tensor complete hsf hsf' hyf (hyf.trans hlf.symm) (Hf yf hyf) (Hg yg hyg)

end Caps

section Rail

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {Λ : Type} [Fintype Λ]
  [DecidableEq Λ] {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ L.K} {σ : Fin R.letters → H}
  {P : H → ∀ a, RefPassage Λ (Fin (R.letterDim a)) L.K}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) L.K} {readers : Fin R.letters → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx R.letterDim [a]) (Λ × WordIdx R.letterDim [a]) L.K}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

/-- **The expansions with unread rail caps on two rails have the same partial sums** at every compressed expression
(`liftEq_withCaps`, `value_wordCapAt`): where the expansion on the rail `rail₀` expands, the expansion on `rail₁`
expands with the same words and the same number of variables, and the two agree at every tuple. -/
theorem liftEq_datumExpansionAt_rail (complete : ∀ t, ∑ g, Pi t g = 1)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (lo : Letter → Fin R.letters)
    (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail₀ rail₁ : Letter → Bool)
    (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) (ws : WordProgram)
    (c : CExpr R.signature) {u v : List (Fin R.letters)} (E : OExpr R.signature u v) (ps : List ℕ)
    (h : CExpr.expandVars (datumExpansionAt lo hdual rail₀ table) ws c = some (⟨u, v, E⟩, ps)) :
    ∃ (E' : OExpr R.signature u v) (ps' : List ℕ),
      CExpr.expandVars (datumExpansionAt lo hdual rail₁ table) ws c = some (⟨u, v, E'⟩, ps') ∧
        ps'.length = ps.length ∧ ∀ y : List (Fin d), y.length = ps.length →
          LiftEq A R.letterDim σ P R.signatureMat Pi readers Θ code hr E ps y E' ps' y :=
  liftEq_withCaps complete readers_complete (datumExpansionAt lo hdual rail₀ table)
    (fun w => some (wordCapAt lo (letterCapOf lo hdual) rail₁ w))
    (fun w e he => ⟨_, rfl, by
      obtain rfl := Option.some.inj he
      exact (value_wordCapAt lo (letterCapOf lo hdual) rail₁ w).trans
        (value_wordCapAt lo (letterCapOf lo hdual) rail₀ w).symm⟩) ws c E ps h

end Rail

section Alternatives

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

open SymPlGH.Evaluation.Summation SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen in
/-- **The alternatives of a conversion pass to the private expression expanded with other caps of the same values**:
the record being the root reading of the lifted terms at the right lift `ρ₀`, the alternatives of a conversion `φL` at
the expansion `Xe` of the private expression give those at the expansion `Xe` with the caps `cap'`
(`liftEq_withCaps`, `marginal_liftRecord_eq_readRoot`). -/
theorem privateAlternatives_withCaps {Q : PlusData} {Ctx : Type} {cb : BitEncoding Ctx} {wsOf : Ctx → WordProgram}
    {cOf : Ctx → CExpr Q.R.signature} (Xe : CompressedExpansion Q.R.signature)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]
    (A : RegAlgebra Λ Q.L.K) (dim : Fin Q.R.letters → ℕ) (σ : Fin Q.R.letters → H)
    (P : H → ∀ a, RefPassage Λ (Fin (dim a)) Q.L.K)
    (mat : ∀ k, Matrix (WordIdx dim (Q.R.signature.output k)) (WordIdx dim (Q.R.signature.input k)) Q.L.K)
    (Pi : H → Q.lists → Matrix (Λ × Λ) (Λ × Λ) Q.L.K)
    (Θ : H → ∀ a, Fin (Q.readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) Q.L.K)
    (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (comul : Matrix (Λ × Λ) Λ Q.L.K) (h ζ : Λ → Q.L.K) (ρ₀ : H)
    (hrec : ∀ (e : Expr Q.R.signature [] []) (ℓ : Expr.Labels Q.lists Q.readers e),
      Q.recOf e ℓ = Expr.readRoot (dim := dim) comul h ζ (Expr.liftTerm A dim σ P mat Pi Q.readers Θ ρ₀ e ℓ))
    (cap' : (w : Word) → Option (OExpr Q.R.signature ((NativeOwner.WordNode.dualWord w ++ w).map Xe.letterOf) []))
    (hcap : ∀ w e, Xe.cap w = some e → ∃ e', cap' w = some e' ∧ Expr.value dim mat e' = Expr.value dim mat e)
    (wsPub : WordProgram) (cPub : CExpr Q.R.signature) (x : Ctx)
    (φL : Program (RecordEntryQuery Ctx Q.labels) (Option (List (Fin Q.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels))))
    {E : OExpr Q.R.signature [] []} {ps : List ℕ} (hE : CExpr.expandVars Q.X wsPub cPub = some (⟨[], [], E⟩, ps))
    (halt : PrivateAlternatives (wsOf := wsOf) (cOf := cOf) Xe wsPub cPub x φL hE) :
    PrivateAlternatives (wsOf := wsOf) (cOf := cOf) { Xe with cap := cap' } wsPub cPub x φL hE := by
  have hrec' : Q.recOf = fun e ℓ => Expr.readRoot (dim := dim) comul h ζ
      (Expr.liftTerm A dim σ P mat Pi Q.readers Θ ρ₀ e ℓ) := by
    funext e ℓ
    exact hrec e ℓ
  intro z
  have hz := halt z
  revert hz
  cases φL.run (x, List.ofFn z) with
  | none => exact id
  | some t =>
      rintro ⟨E', ps', hE', ht, heq⟩
      obtain ⟨E'', ps'', hE'', hl, HL⟩ := liftEq_withCaps (A := A) (σ := σ) (P := P) (Pi := Pi) (Θ := Θ)
        (code := Q.code) (hr := Q.readers_le) complete readers_complete Xe cap' hcap (wsOf x) (cOf x) E' ps' hE'
      refine ⟨E'', ps'', hE'', ht.trans hl.symm, heq.trans ?_⟩
      have h1 : List.ofFn (fun j : Fin ps'.length => t[j.val]'(by have := j.isLt; omega)) = t := by
        apply List.ext_getElem (by simp [ht])
        intro n h₁ h₂
        simp
      have h2 : List.ofFn (fun j : Fin ps''.length => t[j.val]'(by have := j.isLt; omega)) = t := by
        apply List.ext_getElem (by simp [ht, hl])
        intro n h₁ h₂
        simp
      rw [hrec', marginal_liftRecord_eq_readRoot A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le hE' comul h ζ ρ₀,
        marginal_liftRecord_eq_readRoot A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le hE'' comul h ζ ρ₀, h1, h2,
        HL t ht ρ₀]

open SymPlGH.Evaluation.Summation SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen in
/-- **The alternatives of a conversion pass from one rail to another** at the expansion with unread rail caps of the
private expression (`privateAlternatives_withCaps`, `value_wordCapAt`), the record being the root reading of the
lifted terms at the right lift `ρ₀`. -/
theorem privateAlternatives_rail {Q : PlusData} {Ctx : Type} {cb : BitEncoding Ctx} {wsOf : Ctx → WordProgram}
    {cOf : Ctx → CExpr Q.R.signature} (lo : Letter → Fin Q.R.letters) (hdual : ∀ a, lo (dualLetter a) = Q.R.dual (lo a))
    (rail₀ rail₁ : Letter → Bool) (table : ℕ → (u v : Word) → Option (OExpr Q.R.signature (u.map lo) (v.map lo)))
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]
    (A : RegAlgebra Λ Q.L.K) (σ : Fin Q.R.letters → H)
    (P : H → ∀ a, RefPassage Λ (Fin (Q.R.letterDim a)) Q.L.K)
    (Pi : H → Q.lists → Matrix (Λ × Λ) (Λ × Λ) Q.L.K)
    (Θ : H → ∀ a, Fin (Q.readers a) → Matrix (Λ × WordIdx Q.R.letterDim [a]) (Λ × WordIdx Q.R.letterDim [a]) Q.L.K)
    (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (comul : Matrix (Λ × Λ) Λ Q.L.K) (h ζ : Λ → Q.L.K) (ρ₀ : H)
    (hrec : ∀ (e : Expr Q.R.signature [] []) (ℓ : Expr.Labels Q.lists Q.readers e),
      Q.recOf e ℓ = Expr.readRoot (dim := Q.R.letterDim) comul h ζ
        (Expr.liftTerm A Q.R.letterDim σ P Q.R.signatureMat Pi Q.readers Θ ρ₀ e ℓ))
    (wsPub : WordProgram) (cPub : CExpr Q.R.signature) (x : Ctx)
    (φL : Program (RecordEntryQuery Ctx Q.labels) (Option (List (Fin Q.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels))))
    {E : OExpr Q.R.signature [] []} {ps : List ℕ} (hE : CExpr.expandVars Q.X wsPub cPub = some (⟨[], [], E⟩, ps))
    (halt : PrivateAlternatives (wsOf := wsOf) (cOf := cOf) (datumExpansionAt lo hdual rail₀ table) wsPub cPub x φL
      hE) :
    PrivateAlternatives (wsOf := wsOf) (cOf := cOf) (datumExpansionAt lo hdual rail₁ table) wsPub cPub x φL hE :=
  privateAlternatives_withCaps (datumExpansionAt lo hdual rail₀ table) A Q.R.letterDim σ P Q.R.signatureMat Pi Θ
    complete readers_complete comul h ζ ρ₀ hrec (fun w => some (wordCapAt lo (letterCapOf lo hdual) rail₁ w))
    (fun w e he => ⟨_, rfl, by
      obtain rfl := Option.some.inj he
      exact (value_wordCapAt lo (letterCapOf lo hdual) rail₁ w).trans
        (value_wordCapAt lo (letterCapOf lo hdual) rail₀ w).symm⟩) wsPub cPub x φL hE halt

end Alternatives

end SymPlGH.Paper.Section14Record

