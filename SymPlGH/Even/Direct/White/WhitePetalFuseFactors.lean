module

public import SymPlGH.Even.Direct.White.WhitePetalFuseVacua
public import SymPlGH.Even.Direct.SpineHeads

/-!
# The vacuum factors of an owner and their transport across a word

Section 14: an owner in the normal form is `J (ω_B ⊗ ω_A)` with `ω_B` a vacuum of
`Bank_R` or empty and `ω_A` a vacuum of `Bank_L` or empty. A factor is an optional vacuum label; its word is the
flagged one-letter word of its current (`ReplayTable.vacW`) and its state the vacuum coupon (`ReplayTable.vacS`). The
fusion reads its words at the addresses of `FuseAddrs`, which a word program fits (`ReplayTable.FuseFits`).

When a rotation moves a word `X` of a map past its input (Section 14), each factor is carried across `X` by the
transport of its current through `X` with its current legs bent, the current changing to the transported current
(`ReplayTable.crossF`): the map `ReplayTable.tauOpt` (the identity of `X` for an empty factor), and for the two factors
the map `ReplayTable.pairTransE` (`(τ_B ⊗ I_A) (I_(B') ⊗ τ_A)`), which carries the two vacua across `X`
(`ReplayTable.carries_pairTransE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- **The word addresses read by the fusion of a disk** (for Lemma 14.13): the empty word; the
one-letter word of a current
in each orientation; for the word `X` at an address `x` and a current `M`, the input word `X (M, false)` and the output
word `(M', false) X` of the transport of `M` through `X`, `M' = transported X M`; for two currents `L`, `R`, the type
`(C, false) (L, true) (R, true)` of the adjoint of their product. -/
structure FuseAddrs where
  e₀ : ℕ
  letter : ℕ → Bool → ℕ
  transCut : ℕ → ℕ → ℕ
  transWord : ℕ → ℕ → ℕ
  prodWord : ℕ → ℕ → ℕ

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : T.FoldedExtraction)

/-- **A word program fits the addresses of a fusion**, the words at the addresses `cross` being the words a vacuum may
cross: they are old and based at the source one, and the one-letter words of the currents are among them; the
transports are read on their map types (`FoldedExtraction.transportMapNatural`, `transportCoVacuum`), the new current
of a transport the first piece of its output word (Lemma 14.34) and its old current the last piece of its input word
(Lemma 14.24). -/
structure FuseFits (F : FuseAddrs) (ws : WordProgram) (cross : List ℕ) : Prop where
  empty : ws.word F.e₀ = []
  letter : ∀ s, ∀ ω ∈ T.vacua s, ∀ b, ws.word (F.letter (X.vacLetter ω) b) = [(X.vacLetter ω,b)]
  crossOld : ∀ x ∈ cross, (∀ a ∈ ws.word x, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (ws.word x)
  crossLetter : ∀ s, ∀ ω ∈ T.vacua s, F.letter (X.vacLetter ω) true ∈ cross
  transCut : ∀ x ∈ cross, ∀ s, ∀ ω ∈ T.vacua s, ws.word (F.transCut x (X.vacLetter ω)) =
    ws.word x ++ [(X.vacLetter ω,false)]
  transWord : ∀ x ∈ cross, ∀ s, ∀ ω ∈ T.vacua s, ws.word (F.transWord x (X.vacLetter ω)) =
    (X.transported (ws.word x) (X.vacLetter ω),false) :: ws.word x
  prodWord : ∀ s, ∀ ωL ∈ T.vacua s, ∀ ωR ∈ T.vacua s, ws.word (F.prodWord (X.vacLetter ωL) (X.vacLetter ωR)) =
    [(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),false),(X.vacLetter ωL,true),(X.vacLetter ωR,true)]
  transHead : ∀ x ∈ cross, ∀ s, ∀ ω ∈ T.vacua s, HeadOne ws (F.transWord x (X.vacLetter ω))
  transLast : ∀ x ∈ cross, ∀ s, ∀ ω ∈ T.vacua s, LastOne ws (F.transCut x (X.vacLetter ω))

/-- A factor of the shore `s`: empty, or a vacuum of the bank of `s`. -/
def FactorOK (s : Bool) (o : Option ℕ) : Prop := ∀ ω, o = some ω → ω ∈ T.vacua s

/-- The empty factor is correct. -/
theorem factorOK_none (s : Bool) : T.FactorOK s none := fun _ h => by cases h

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- The word of a factor: the flagged one-letter word of its current, or the empty word. -/
def vacW : Option ℕ → Word
  | none => []
  | some ω => [(X.vacLetter ω,true)]

/-- The state of a factor: its vacuum coupon, or the unit of the empty word. -/
def vacS : Option ℕ → List ℕ → K
  | none => fun x => if x = [] then 1 else 0
  | some ω => fun x => T.alphabet.coupon ω [] [(X.vacLetter ω,true)] x []

/-- The factor after its current is carried across the word `Xw`; the empty word keeps the factor (Section 14: the empty
word gives the identity). -/
def crossF (Xw : Word) (o : Option ℕ) : Option ℕ :=
  if Xw = [] then o else o.map fun ω => X.vacuumOf (X.transported Xw (X.vacLetter ω))

/-- The empty word keeps the factor. -/
theorem crossF_nil (o : Option ℕ) : X.crossF [] o = o := by
  simp [crossF]

/-- Across a word that is not empty the current of the factor is transported. -/
theorem crossF_of_ne {Xw : Word} (h : Xw ≠ []) (o : Option ℕ) :
    X.crossF Xw o = o.map fun ω => X.vacuumOf (X.transported Xw (X.vacLetter ω)) := by
  simp [crossF, h]

/-- The identity of the word of a factor. -/
def idOpt (F : FuseAddrs) : Option ℕ → Expr
  | none => .identity F.e₀
  | some ω => .identity (F.letter (X.vacLetter ω) true)

/-- The vacuum of a factor as a recipe: the vacuum coupon on its word, or the identity of the empty word. -/
def vexprE (F : FuseAddrs) : Option ℕ → Expr
  | none => .identity F.e₀
  | some ω => .coupon ω F.e₀ (F.letter (X.vacLetter ω) true)

/-- Crossing a word keeps a factor correct. -/
theorem factorOK_crossF {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) {Xw : Word}
    (old : ∀ a ∈ Xw, a.1 ∈ T.oldLetters) (based : PathChain T.letterPath 1 Xw) : T.FactorOK s (X.crossF Xw o) := by
  by_cases hX : Xw = []
  · subst hX
    rw [X.crossF_nil]
    exact h
  intro ω' e
  rw [X.crossF_of_ne hX] at e
  cases o with
  | none => cases e
  | some ω =>
    simp only [Option.map_some,Option.some.injEq] at e
    subst e
    exact (X.transportMem s ω (h ω rfl) Xw old based).1

variable {F : FuseAddrs} {ws : WordProgram} {cross : List ℕ}

/-- **The identity of the word of a factor.** -/
theorem ndn_idOpt (fits : T.FuseFits X F ws cross) {ps : List (ℕ × Blocks K)} {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o) :
    (X.idOpt F o).NDen T.alphabet ws ps (X.vacW o) (X.vacW o) (fun a b => if a = b then 1 else 0) := by
  cases o with
  | none => exact (Expr.ndn_identity (A := T.alphabet) (ws := ws) (ps := ps) F.e₀).cast fits.empty fits.empty
  | some ω =>
    exact (Expr.ndn_identity (A := T.alphabet) (ws := ws) (ps := ps) _).cast (fits.letter s ω (h ω rfl) true)
      (fits.letter s ω (h ω rfl) true)

/-- **The vacuum of a factor as a recipe** denotes the state of the factor. -/
theorem den_vexprE (fits : T.FuseFits X F ws cross) {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) :
    (X.vexprE F o).Den T.alphabet ws [] (X.vacW o) (fun y _ => X.vacS o y) := by
  cases o with
  | none =>
    refine ((Expr.den_identity (A := T.alphabet) (ws := ws) F.e₀).cast fits.empty fits.empty).congr fun y i vy vi => ?_
    cases vi
    rfl
  | some ω =>
    have e := fits.letter s ω (h ω rfl) true
    refine ((Expr.den_coupon (A := T.alphabet) (ws := ws) ω F.e₀ _).cast fits.empty e).congr fun y i _ vi => ?_
    cases vi
    simp only [vacS,fits.empty,e]

variable (F ws) in
/-- **The transport of a factor across the word at `x`**, its current legs bent: the identity of `X` for an empty
factor, and the identity of the word of the factor across the empty word (Section 14: the empty word gives the
identity).
-/
def tauOpt (x : ℕ) : Option ℕ → Expr
  | none => .identity x
  | some ω => if ws.word x = [] then .identity (F.letter (X.vacLetter ω) true) else
      T.tauE F.e₀ x (F.transCut x (X.vacLetter ω)) (F.transWord x (X.vacLetter ω))
        (F.letter (X.vacLetter ω) false) (F.letter (X.vacLetter ω) true)
        (F.letter (X.transported (ws.word x) (X.vacLetter ω)) false)
        (F.letter (X.transported (ws.word x) (X.vacLetter ω)) true)

/-- Across the empty word a factor is passed by the identity of its word. -/
theorem tauOpt_nil {x ω : ℕ} (h : ws.word x = []) :
    X.tauOpt F ws x (some ω) = .identity (F.letter (X.vacLetter ω) true) := by
  simp [tauOpt, h]

/-- Across a word that is not empty a factor is passed by the bent transport of its current. -/
theorem tauOpt_of_ne {x ω : ℕ} (h : ws.word x ≠ []) :
    X.tauOpt F ws x (some ω) = T.tauE F.e₀ x (F.transCut x (X.vacLetter ω)) (F.transWord x (X.vacLetter ω))
      (F.letter (X.vacLetter ω) false) (F.letter (X.vacLetter ω) true)
      (F.letter (X.transported (ws.word x) (X.vacLetter ω)) false)
      (F.letter (X.transported (ws.word x) (X.vacLetter ω)) true) := by
  simp [tauOpt, h]

/-- The scale of the transport of a factor across `Xw`: the inverse of the scale of its vacuum law; one across the
empty word. -/
def tauScale (Xw : Word) : Option ℕ → K
  | none => 1
  | some ω => if Xw = [] then 1 else (((X.transportScale Xw (X.vacLetter ω))⁻¹ : Kˣ) : K)

/-- The entries of the transport of a factor across `Xw`, its current legs bent; the identity across the empty word. -/
def tauG (Xw : Word) : Option ℕ → List ℕ → List ℕ → K
  | none => fun o i => if o = i then 1 else 0
  | some ω => if Xw = [] then fun o i => if o = i then 1 else 0 else
      fun o i => T.old.coupon T.transportLabel (Xw ++ [(X.vacLetter ω,false)])
        ((X.transported Xw (X.vacLetter ω),false) :: Xw) (i.take 1 ++ o.take Xw.length) (i.drop 1 ++ o.drop Xw.length)

/-- **The transport of a factor is natural.** -/
theorem ndn_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool}
    {o : Option ℕ} (h : T.FactorOK s o) :
    (X.tauOpt F ws x o).NDen T.alphabet ws T.strandPasses (X.vacW (X.crossF (ws.word x) o) ++ ws.word x)
      (ws.word x ++ X.vacW o) (X.tauG (ws.word x) o) := by
  obtain ⟨oldX,basedX⟩ := fits.crossOld x hx
  cases o with
  | none =>
    exact (Expr.ndn_identity (A := T.alphabet) (ws := ws) (ps := T.strandPasses) x).cast (by simp [vacW,crossF])
      (by simp [vacW])
  | some ω =>
    have hω := h ω rfl
    by_cases hX : ws.word x = []
    · rw [X.tauOpt_nil hX]
      have e : X.tauG (ws.word x) (some ω) = fun o i => if o = i then 1 else 0 := by simp [tauG, hX]
      rw [e]
      exact (Expr.ndn_identity (A := T.alphabet) (ws := ws) (ps := T.strandPasses) _).cast
        (by rw [fits.letter s ω hω true, hX, X.crossF_nil]; rfl) (by rw [fits.letter s ω hω true, hX]; rfl)
    rw [X.tauOpt_of_ne hX]
    have e : X.tauG (ws.word x) (some ω) = fun o i => T.old.coupon T.transportLabel
        (ws.word x ++ [(X.vacLetter ω,false)]) ((X.transported (ws.word x) (X.vacLetter ω),false) :: ws.word x)
        (i.take 1 ++ o.take (ws.word x).length) (i.drop 1 ++ o.drop (ws.word x).length) := by
      simp [tauG, hX]
    rw [e]
    obtain ⟨hω',lω'⟩ := X.transportMem s ω hω (ws.word x) oldX basedX
    have hm' : ∀ b, ws.word (F.letter (X.transported (ws.word x) (X.vacLetter ω)) b) =
        [(X.transported (ws.word x) (X.vacLetter ω),b)] := by
      intro b
      have := fits.letter s _ hω' b
      rwa [lω'] at this
    have N := ndn_tauE oldX (X.letterOld s ω hω) basedX fits.empty rfl (fits.transCut x hx s ω hω)
      (fits.transWord x hx s ω hω) (fits.letter s ω hω false) (fits.letter s ω hω true) (hm' false) (hm' true)
    refine N.cast ?_ rfl
    simp only [vacW,X.crossF_of_ne hX,Option.map_some,lω']

/-- **The transport of a factor carries its vacuum across the word.** -/
theorem carries_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool}
    {o : Option ℕ} (h : T.FactorOK s o) :
    CarriesVacua T.alphabet.dim (X.vacW (X.crossF (ws.word x) o)) (ws.word x) (X.vacW o) (X.tauG (ws.word x) o)
      (X.vacS (X.crossF (ws.word x) o)) (X.vacS o) (X.tauScale (ws.word x) o) := by
  obtain ⟨oldX,basedX⟩ := fits.crossOld x hx
  cases o with
  | none =>
    intro z y u _ _ vu
    cases vu
    simp [sumOver,vacW,crossF,vacS,tauG,tauScale]
  | some ω =>
    have hω := h ω rfl
    by_cases hX : ws.word x = []
    · intro z y u vz vy vu
      rw [hX] at vz vy
      cases vz
      cases vy
      simp only [hX, X.crossF_nil, tauG, tauScale, ↓reduceIte, List.nil_append, List.append_nil, one_mul, mul_one]
      exact MagicBlocks.sumOver_delta _ _ u vu _
    obtain ⟨-,lω'⟩ := X.transportMem s ω hω (ws.word x) oldX basedX
    intro z y u vz vy vu
    have law := tauE_vacuum hω oldX basedX z y vz vy u vu
    simp only [vacW,X.crossF_of_ne hX,Option.map_some,lω',vacS,tauG,tauScale,hX,↓reduceIte]
    exact law

variable (F ws) in
/-- **The transport of the two factors across the word at `x`** (Section 14, one factor at a time):
`(τ_B ⊗ I_A) (I_(B') ⊗ τ_A)`. -/
def pairTransE (x : ℕ) (fb fa : Option ℕ) : Expr :=
  .comp (.tensor (X.idOpt F (X.crossF (ws.word x) fb)) (X.tauOpt F ws x fa))
    (.tensor (X.tauOpt F ws x fb) (X.idOpt F fa))

/-- **The transport of the two factors is natural**, with its entries the composite of the two inverse transports. -/
theorem ndn_pairTransE (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross)
    {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    (X.pairTransE F ws x fb fa).NDen T.alphabet ws T.strandPasses
      (X.vacW (X.crossF (ws.word x) fb) ++ (X.vacW (X.crossF (ws.word x) fa) ++ ws.word x))
      ((ws.word x ++ X.vacW fb) ++ X.vacW fa)
      (fun o i => sumOver T.alphabet.dim ((X.vacW (X.crossF (ws.word x) fb) ++ ws.word x) ++ X.vacW fa) (fun m =>
        (X.tauG (ws.word x) fb (o.take (ws.word x ++ X.vacW fb).length)
            (m.take (X.vacW (X.crossF (ws.word x) fb) ++ ws.word x).length) *
          (if o.drop (ws.word x ++ X.vacW fb).length = m.drop (X.vacW (X.crossF (ws.word x) fb) ++ ws.word x).length
            then 1 else 0)) *
        ((if m.take (X.vacW (X.crossF (ws.word x) fb)).length = i.take (X.vacW (X.crossF (ws.word x) fb)).length
            then 1 else 0) *
          X.tauG (ws.word x) fa (m.drop (X.vacW (X.crossF (ws.word x) fb)).length)
            (i.drop (X.vacW (X.crossF (ws.word x) fb)).length)))) := by
  obtain ⟨oldX,basedX⟩ := fits.crossOld x hx
  have N1 := (Expr.ndn_tensor (X.ndn_idOpt fits (ps := T.strandPasses) (X.factorOK_crossF hb oldX basedX))
    (X.ndn_tauOpt fits hx ha)).cast rfl (List.append_assoc _ _ _).symm
  have N2 := Expr.ndn_tensor (X.ndn_tauOpt fits hx hb) (X.ndn_idOpt fits (ps := T.strandPasses) ha)
  exact Expr.ndn_comp N1 N2

/-- **The transport of the two factors carries both vacua across the word.** -/
theorem carries_pairTransE (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross)
    {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    CarriesVacua T.alphabet.dim (X.vacW (X.crossF (ws.word x) fb) ++ X.vacW (X.crossF (ws.word x) fa)) (ws.word x)
      (X.vacW fb ++ X.vacW fa)
      (fun o i => sumOver T.alphabet.dim ((X.vacW (X.crossF (ws.word x) fb) ++ ws.word x) ++ X.vacW fa) (fun m =>
        (X.tauG (ws.word x) fb (o.take (ws.word x ++ X.vacW fb).length)
            (m.take (X.vacW (X.crossF (ws.word x) fb) ++ ws.word x).length) *
          (if o.drop (ws.word x ++ X.vacW fb).length = m.drop (X.vacW (X.crossF (ws.word x) fb) ++ ws.word x).length
            then 1 else 0)) *
        ((if m.take (X.vacW (X.crossF (ws.word x) fb)).length = i.take (X.vacW (X.crossF (ws.word x) fb)).length
            then 1 else 0) *
          X.tauG (ws.word x) fa (m.drop (X.vacW (X.crossF (ws.word x) fb)).length)
            (i.drop (X.vacW (X.crossF (ws.word x) fb)).length))))
      (fun y => X.vacS (X.crossF (ws.word x) fb) (y.take (X.vacW (X.crossF (ws.word x) fb)).length) *
        X.vacS (X.crossF (ws.word x) fa) (y.drop (X.vacW (X.crossF (ws.word x) fb)).length))
      (fun y => X.vacS fb (y.take (X.vacW fb).length) * X.vacS fa (y.drop (X.vacW fb).length))
      (X.tauScale (ws.word x) fb * X.tauScale (ws.word x) fa) :=
  CarriesVacua.pair (X.carries_tauOpt fits hx hb) (X.carries_tauOpt fits hx ha)
    fun z u₁ u₂ u₁' u₂' y vz vu₁ vu₂ vu₁' _ _ =>
      carriesPair_point _ _ z u₁ u₂ u₁' u₂' y (fuseValid_length vz) (fuseValid_length vu₁)
        (fuseValid_length vu₁') vu₂ vu₁'

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
