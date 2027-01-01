module

public import SymPlGH.Even.Direct.Route.RouteTDReaders
public import SymPlGH.Even.Direct.RecordDecorated

/-!
# The typed letters of the reading of the walk of the route

See Lemmas 13.19, 13.25 and 14.37: the typed reading of the walk reads the letters of the
decorated program by the letters of the typed datum (`EvenDatumCore.lo`). Every letter of the typed datum is the typed
letter of its untyped letter at a lift (`routeLifted_lo_untyped`), the typed names being distinct when the names are
(`typedNames_nodup`), and the typed letter of a dual letter is the dual letter (`lo_dualDeco`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Letters

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The typed names are distinct** when the names are: a typed name determines its name and its lift
(`typedName_injective`). -/
theorem typedNames_nodup {names : List ℕ} (hnd : names.Nodup) : (typedNames V names).Nodup := by
  unfold typedNames
  refine List.nodup_flatMap.mpr ⟨fun n _ => (Finset.nodup_toList _).map fun l l' h =>
    (typedName_injective V h).2, hnd.imp fun {n n'} hne => ?_⟩
  intro c hc hc'
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hc
  obtain ⟨l', -, h⟩ := List.mem_map.mp hc'
  exact hne (typedName_injective V h).1.symm

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) (C₀ : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V)

/-- **Every letter of the typed datum is the typed letter of its untyped letter at a lift** (Lemma 13.19): the letter
of a typed name `(n, l')` in an orientation is the lifted letter of `(n, o)` at `l'`, or at `(s (n, o))⁻¹ * l'` in the
backward orientation. -/
theorem routeLifted_lo_untyped (hnd : names.Nodup) (b : Fin (2 * (typedNames V names).length)) :
    ∃ l, b = (routeLifted C f conj s).lo l (C₀.lo ((Nat.unpair (untypedLetter b).1).1, (untypedLetter b).2)) := by
  obtain ⟨n, hn, l', hc⟩ := (mem_typedNames V).mp
    (List.getElem_mem (l := typedNames V names) (nameOf b).isLt)
  have hu : untypedLetter (C₀.lo ((Nat.unpair (untypedLetter b).1).1, (untypedLetter b).2)) =
      (n, (untypedLetter b).2) := by
    have h1 : (Nat.unpair (untypedLetter b).1).1 = n := by
      change (Nat.unpair (typedNames V names)[nameOf b]).1 = n
      rw [show (typedNames V names)[nameOf b] = typedName V n l' from hc, typedName_name]
    rw [h1]
    exact untypedLetter_lo C₀ (x := (n, (untypedLetter b).2)) hn
  refine ⟨if (untypedLetter b).2 then (s (n, (untypedLetter b).2))⁻¹ * l' else l', ?_⟩
  change b = C.lo (typedLetter s (untypedLetter (C₀.lo ((Nat.unpair (untypedLetter b).1).1,
    (untypedLetter b).2))) _)
  rw [hu]
  have ht : typedLetter s (n, (untypedLetter b).2)
      (if (untypedLetter b).2 then (s (n, (untypedLetter b).2))⁻¹ * l' else l') = untypedLetter b := by
    unfold typedLetter
    have hname : typedName V n (if (untypedLetter b).2 then s (n, (untypedLetter b).2) *
        (if (untypedLetter b).2 then (s (n, (untypedLetter b).2))⁻¹ * l' else l')
        else (if (untypedLetter b).2 then (s (n, (untypedLetter b).2))⁻¹ * l' else l')) = (untypedLetter b).1 := by
      have hc' : (untypedLetter b).1 = typedName V n l' := hc
      rw [hc']
      cases (untypedLetter b).2 <;> simp
    exact Prod.ext hname rfl
  rw [ht]
  exact (EvenDatumCore.lo_untypedLetter C (typedNames_nodup hnd) b).symm

variable (X : CompressedExpansion (C₀.datum f conj).signature)

variable {C₀ f conj s X}

end Letters

end SymPlGH.Record.Direct
