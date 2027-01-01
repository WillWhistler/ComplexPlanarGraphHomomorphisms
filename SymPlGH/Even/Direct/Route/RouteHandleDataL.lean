module

public import SymPlGH.Even.Direct.Route.RouteHandleNamedL
public import SymPlGH.Even.Direct.Route.RouteIslandDataL

/-!
# The keys of the handles at the lifts of the island cores of the route

Lemma 14.37, at the lifts of the letters
(Section 14).

On the untyped expansion of the route with the leaf entries kept on the words of the leaves
(`C.routeExpansion f conj railT D.keptTable`), the entries at the labels of the local maps are among the listed local
entries of the data of the island cores, and the leaf entries among the listed leaf entries
(`finite_localKeysL`, `finite_leafKeysL`). So the entries of the local maps lie in a fixed finite list with bounded
words and reader slots (`exists_localKeysL`), and the keys of the leaves whose port words carry names of the datum lie
in a fixed finite list with bounded words, variables, word nodes and output words (`exists_leafKeysL`): the key data of
the island equation of the walk at the lifts at named letters (`routeIslPL_walk_named`). The handles at the lifts of
the gates and of the identities of the ports are none at the ports of more than `K` letters (`gateHL_none`,
`idLHL_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The gates and the identities of the ports beyond the bound -/

section GatesNone

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R R₀.letters H)
  (mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (ML : MultLines M hsize) (P : ProbeTables M hsize Λ val)
  (far dualL : Fin R₀.letters → Fin R₀.letters)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
    SymPlGH.Evaluation.Odd.Record.Expr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
  (gl : ∀ a Q, SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms readers (gate a Q))

/-- **The gate handle at the lifts is none at the ports of more than `K` letters.** -/
theorem gateHL_none (K : ℕ) (wt : Λ → ℕ) (a : Fin R₀.letters) (Q : List (Fin R₀.letters)) (ρ : H) (h : R.Perms)
    (s : H) (hQ : K < Q.length) :
    gateHL (laws := laws) T mat A readers hreaders ML P far dualL nextPort gate gl K wt a Q ρ h s = none := by
  unfold gateHL
  exact ite_eq_right (fun h' => absurd h' (by omega))

/-- **The handle at the lifts of the identity of a port is none at the ports of more than `K` letters.** -/
theorem idLHL_none (K : ℕ) (wt : Λ → ℕ) (Q : List (Fin R₀.letters)) (ρ : H) (h : R.Perms) (s : H)
    (hQ : K < Q.length) : idLHL (laws := laws) T mat A readers hreaders ML P K wt Q ρ h s = none := by
  unfold idLHL
  exact ite_eq_right (fun h' => absurd h' (by omega))

end GatesNone

/-! ## The keys at the route -/

section Keys

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) (railT : Letter → Bool)

/-- **The keys with an entry at the local labels are among the listed local entries.** -/
theorem finite_localKeysL : {k : ℕ × Word × Word | (D.closeL k.1 || D.localL k.1) = true ∧
    ((C.routeExpansion f conj railT D.keptTable).table k.1 k.2.1 k.2.2).isSome}.Finite := by
  refine D.locals.toFinset.finite_toSet.subset ?_
  rintro ⟨l, u, v⟩ ⟨hl, hsome⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
  exact List.mem_toFinset.mpr (D.locals_mem l u v e' hl (D.keptTable_some he').1)

/-- **The keys with an entry at the leaf labels are among the listed leaf entries**: the kept leaf entries are on the
words of the leaves. -/
theorem finite_leafKeysL : {k : ℕ × Word × Word | D.leafL k.1 = true ∧
    ((C.routeExpansion f conj railT D.keptTable).table k.1 k.2.1 k.2.2).isSome}.Finite := by
  refine D.leafEntries.toFinset.finite_toSet.subset ?_
  rintro ⟨l, u, v⟩ ⟨hl, hsome⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨ht, hz⟩ := D.keptTable_some he'
  exact List.mem_toFinset.mpr (D.leafEntries_mem l u v e' hl ht (hz hl))

/-- **The entries of the local maps of the route lie in a fixed finite list, with bounded words and reader slots**
(Lemma 14.37): the local key data of `routeIslPL_walk_named`. -/
theorem exists_localKeysL : ∃ (KLE : List (ℕ × Word × Word)) (KW KT : ℕ),
    (∀ l, (D.closeL l || D.localL l) = true → ∀ u v e', (C.routeExpansion f conj railT D.keptTable).table l u v =
      some e' → (l, u, v) ∈ KLE) ∧ (∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW) ∧
    ∀ l, (D.closeL l || D.localL l) = true → ∀ u v e', (C.routeExpansion f conj railT D.keptTable).table l u v =
      some e' → (readSlots e').length ≤ KT := by
  obtain ⟨KLE, KW, KT, h, hK⟩ := exists_localKeys (C.routeExpansion f conj railT D.keptTable)
    (fun l => D.closeL l || D.localL l) (D.finite_localKeysL railT)
  exact ⟨KLE, KW, KT, fun l hl u v e' he' => (h l u v e' hl he').1, hK, fun l hl u v e' he' => (h l u v e' hl he').2⟩

/-- **The keys of the leaves of the route whose port words carry names of the datum lie in a fixed finite list, with
bounded words, variables, word nodes and output words** (Lemma 14.37): the leaf key data of
`routeIslPL_walk_named`, at every word program. -/
theorem exists_leafKeysL (names₀ : List ℕ) :
    ∃ (KLF : List (List CToken × List (Word × Word))) (KW NV NW KO : ℕ),
      ∀ (ws : WordProgram) (c : CExpr (C.datum f conj).signature),
        (∀ p ∈ CExpr.portWords ws c, (∀ a ∈ p.1, a.1 ∈ names₀) ∧ ∀ a ∈ p.2, a.1 ∈ names₀) →
        isLeafC D.leafL c = true → LeafTie ws c →
        ∀ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
          CExpr.expandVars (C.routeExpansion f conj railT D.keptTable) ws c = some (E, ps) →
            shapeKey ws c ∈ KLF ∧ (∀ p ∈ CExpr.portWords ws c, p.1.length ≤ KW ∧ p.2.length ≤ KW) ∧
              nVars c ≤ NV ∧ nWord c ≤ NW ∧ E.2.1.length ≤ KO :=
  exists_leafKeysAt (C.routeExpansion f conj railT D.keptTable) D.leafL (finite_namedLetters names₀)
    (D.finite_leafKeysL railT)

end RouteIslandC

end Keys

end SymPlGH.Record.Direct
