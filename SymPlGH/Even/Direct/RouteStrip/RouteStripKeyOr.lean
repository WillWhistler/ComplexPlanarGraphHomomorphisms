module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey
public import SymPlGH.Even.Direct.CExprMapSig
public import SymPlGH.Even.Direct.OracleFitsMapSig
public import SymPlGH.Evaluation.Odd.Record.MirrorDatum

/-!
# The strip value of a word subdivision at the visit of the walk

See Lemmas 14.36 and 14.37, at the lifts of the letters
(Lemma 14.37).

The strip value of the oracle at a word subdivision, a run of the typed copy of its key node `n` and then the reference
under the unit to the typed copy of `n` at the right lift `ρ` of the strip (`wordNodesFit_stripKeyOracle`), is a
concatenation of two parts of the length of `n`, the second reading the reference to the key `(n, false)` at the lift
`stripLift … n false ρ = ρ` (`stripKeyOr_of_shape`, from `stripValue_of_norm`). A condition at the strip tables at
their right lifts holds at every strip visit of the walk at its own right lift and offset (`wordNodesFit_strip_visit`,
`wordNodesFit_strip_coreReached`), also for the expression with its coupons mapped into the datum with mirrors, whose
output words are those of the expression (`outLettersC_mapSig`, `wordNodesFit_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Along the embedding into the datum with mirrors -/

section MapSig

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (f : Fin R₀.signature.coupons → Fin R₀.withMirrors.signature.coupons)
  (hin : ∀ k, R₀.withMirrors.signature.input (f k) = R₀.signature.input k)
  (hout : ∀ k, R₀.withMirrors.signature.output (f k) = R₀.signature.output k)
  (X : CompressedExpansion R₀.signature) (X' : CompressedExpansion R₀.withMirrors.signature) (ws : WordProgram)

include hout in
/-- **The output letters of an expression with its coupons mapped are those of the expression**, over expansions with
the same letters. -/
theorem outLettersC_mapSig (hlet : ∀ x, X'.letterOf x = X.letterOf x) :
    ∀ c : CExpr R₀.signature, outLettersC X' ws (CExpr.mapSig f c) = outLettersC X ws c
  | .occ k => hout k
  | .read _ => rfl
  | .select _ => rfl
  | .identity q => List.map_congr_left fun x _ => hlet x
  | .cup q => List.map_congr_left fun x _ => hlet x
  | .cap _ => rfl
  | .table _ _ t => List.map_congr_left fun x _ => hlet x
  | .comp _ g => outLettersC_mapSig hlet g
  | .tensor a b => by
      show outLettersC X' ws (CExpr.mapSig f a) ++ outLettersC X' ws (CExpr.mapSig f b) = _
      rw [outLettersC_mapSig hlet a, outLettersC_mapSig hlet b]
      rfl

include hout in
/-- **A condition at every word node of an expression gives it at every word node of the expression with its coupons
mapped**, read at the same right lifts and offsets, when the conditions agree at the word nodes. -/
theorem wordNodesFit_mapSig (hlet : ∀ x, X'.letterOf x = X.letterOf x)
    {Q : H → CExpr R₀.signature → ℕ → Prop} {Q' : H → CExpr R₀.withMirrors.signature → ℕ → Prop}
    (hT : ∀ ρ l s t off, Q ρ (.table l s t) off → Q' ρ (.table l s t) off)
    (hI : ∀ ρ q off, Q ρ (.identity q) off → Q' ρ (.identity q) off)
    (hU : ∀ ρ q off, Q ρ (.cup q) off → Q' ρ (.cup q) off)
    (hA : ∀ ρ q off, Q ρ (.cap q) off → Q' ρ (.cap q) off) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ), WordNodesFit T X ws Q ρ c off →
      WordNodesFit (R₀ := R₀.withMirrors) T X' ws Q' ρ (CExpr.mapSig f c) off
  | _, .occ _, _, _ => trivial
  | _, .read _, _, _ => trivial
  | _, .select _, _, _ => trivial
  | ρ, .table l s t, off, h => hT ρ l s t off h
  | ρ, .identity q, off, h => hI ρ q off h
  | ρ, .cup q, off, h => hU ρ q off h
  | ρ, .cap q, off, h => hA ρ q off h
  | ρ, .comp a b, off, h => by
      refine ⟨wordNodesFit_mapSig hlet hT hI hU hA ρ a off h.1, ?_⟩
      exact (congrArg (fun k => WordNodesFit (R₀ := R₀.withMirrors) T X' ws Q' ρ (CExpr.mapSig f b) (off + k))
        (nWord_mapSig f a)).mpr (wordNodesFit_mapSig hlet hT hI hU hA ρ b _ h.2)
  | ρ, .tensor a b, off, h => by
      have hp : EvenProg.outPC (R₀ := R₀.withMirrors) T X' ws (CExpr.mapSig f b) = EvenProg.outPC T X ws b := by
        unfold EvenProg.outPC
        rw [outLettersC_mapSig f hout X X' ws hlet b]
        rfl
      refine ⟨?_, ?_⟩
      · show WordNodesFit (R₀ := R₀.withMirrors) T X' ws Q'
          ((EvenProg.outPC (R₀ := R₀.withMirrors) T X' ws (CExpr.mapSig f b))⁻¹ * ρ) (CExpr.mapSig f a) off
        rw [hp]
        exact wordNodesFit_mapSig hlet hT hI hU hA _ a off h.1
      · exact (congrArg (fun k => WordNodesFit (R₀ := R₀.withMirrors) T X' ws Q' ρ (CExpr.mapSig f b) (off + k))
          (nWord_mapSig f a)).mpr (wordNodesFit_mapSig hlet hT hI hU hA ρ b _ h.2)

end MapSig

/-! ## At the strip visits of the walk -/

section Visits

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  {R : RecordDatum L} {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}

/-- **A condition at the strip tables at their right lifts holds at every strip visit reached in the walk of a core**
at its right lift and offset (`wordNodesFit_coreReached`). -/
theorem wordNodesFit_strip_coreReached {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b}
    {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {N q : ℕ} (Wk : CoreWalk R R₀.signature H d mv (Fin N → Fin q))
    (Ev : CoreEval Wk M hsize Λ val) (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin R₀.signature.coupons → Bool)
    (stripL : ℕ → Bool) {Φ : H → ℕ → Prop} (houtP : ∀ g, Wk.outP g = EvenProg.outPC T X ws g)
    {p₀ p : CoreVisit.Of Wk × ℕ × ℕ} (h : CoreReachedAt Wk Ev leafL nC carries p₀ p)
    (h₀ : WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → Φ ρ off)
      p₀.1.row.ρ p₀.1.row.node p₀.1.row.off)
    {l : ℕ} {a b : ℕ × Bool} {rest : CExpr R₀.signature} (hnode : p.1.row.node = .comp (.table l a b) rest)
    (hsl : stripL l = true) : Φ p.1.row.ρ p.1.row.off := by
  have hw := wordNodesFit_coreReached T X ws Wk Ev leafL nC carries houtP h h₀
  rw [hnode] at hw
  exact hw.1 l a b rfl hsl

end Visits

/-! ## The strip value at the key of the word table -/

section Or

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (C₀ : EvenDatumCore K' e names dimOf) {N q : ℕ}
  (lo : Letter → Fin (2 * names.length)) (tl : Letter → Equiv.Perm R → Letter) (P : DecoProgram)
  (DT : (Fin N → Fin q) → DecoReading (C.datum f conj))
  (hmate : ∀ x, (routeLifted C f conj s).σ (lo (dualLetter x)) = ((routeLifted C f conj s).σ (lo x))⁻¹)
  (hdl : ∀ x l, tl (dualLetter x) ((routeLifted C f conj s).σ (lo x) * l) = dualLetter (tl x l))

end Or

end SymPlGH.Record.Direct
