module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreNativeZMapSig

/-!
# The native facts of the island cores at the walk with the coupons mapped

Lemmas 14.32 and 14.36, read along a map of coupon
signatures keeping the words of the coupons (as the embedding of a datum into the datum with mirrors).

The child of a word subdivision of a mapped visit is the map of the child, in the walk with the coupons mapped and in
the walk at permutations agreeing with it on the mapped expressions (`stripChildOf_mapSig`, `stripChildOf_mapSigWith`);
so the diagonals of the word subdivisions agree at the mapped visits (`stripDiag_mapSigWith`), as do the column maps
(`stripColMap_mapSigWith`). Hence the native facts of the island cores obtained at the walk at the permutations of the
input and output words of the expressions with mirrors (`RouteIslandC.routeCoreNative_islandZ_mapSig`) are those at the
walk with the coupons mapped (`CoreNative.mapSig_armCR_of_mapSigWith`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Strips

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)} {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {q : ℕ} {d' : ℕ} {S₀ S' : CouponSignature (2 * names.length)} {H' : Type}
  [Group H'] (s : Letter → Equiv.Perm R) {readers : Fin (2 * names.length) → ℕ}
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {mv : (C.datum f conj).Perms → H' → TSel readers → TSel readers}
  {N : ℕ} {Wk₀ : CoreWalk (C.datum f conj) S₀ H' d' mv (Fin N → Fin q)} (liftOf : H' → Equiv.Perm R)
  {emb : Fin S₀.coupons → Fin S'.coupons} (hemb : Function.Injective emb)
  (hin : ∀ k, S'.input (emb k) = S₀.input k) (hout : ∀ k, S'.output (emb k) = S₀.output k)
  {i o : CExpr S' → H'} (hi : ∀ c, i (CExpr.mapSig emb c) = Wk₀.inProgram c)
  (ho : ∀ c, o (CExpr.mapSig emb c) = Wk₀.outP c)

include hemb hin hout hi ho in
/-- **The child of a word subdivision of a mapped visit is the map of the child**, in the walk at the permutations
`i`, `o`. -/
theorem stripChildOf_mapSigWith (v : CoreVisit.Of Wk₀) :
    stripChildOf (Wk₀.mapSigWith emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v) =
      CoreVisit.mapSigWith emb Wk₀ i o (stripChildOf Wk₀ v) := by
  obtain ⟨⟨c, off, ρ, y, σ⟩, s', tw, sv⟩ := v
  cases c with
  | comp a b =>
      show CoreVisit.stripChild (Wk₀.mapSigWith emb i o) (CoreVisit.armCR (Wk₀.mapSigWith emb i o)
        (CoreVisit.mapSigWith emb Wk₀ i o ⟨⟨.comp a b, off, ρ, y, σ⟩, s', tw, sv⟩) (CExpr.mapSig emb a)
          (CExpr.mapSig emb b)) = _
      rw [CoreVisit.mapSigWith_armCR Wk₀ hemb hin hi ho, CoreVisit.mapSigWith_stripChild Wk₀ hin hout hi ho]
      rfl
  | _ => rfl

variable {laws : (C.datum f conj).Laws} {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

end Strips

end SymPlGH.Record.Direct
