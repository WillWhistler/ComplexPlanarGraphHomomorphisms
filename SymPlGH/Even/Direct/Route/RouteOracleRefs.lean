module

public import SymPlGH.Even.Direct.Route.RouteOracleExt
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.Replay.ReplayOracleCap
public import SymPlGH.Even.Direct.Route.RouteHandleRefs

/-!
# The nodes read by the oracle of the base of the route

Lemma 14.37, at the typed datum of Sections 13 and 14.

The oracle of the base of the route (`routeOracleExt`) is the typed oracle of the table of its turns at the offsets of
the word nodes and the typed term of the table above them. A term typed at the lifts of its letters or from a left
lift reads typed copies of the nodes the term reads (`refsIn_typedSelL`, `refsIn_typedSelZ`), so the oracle of the
base reads the empty node or typed copies of the nodes read by the turns (`refsIn_routeOracleExt`). The turns split by
the kinds of their keys read the nodes read by the turns: the split of a read cup, a read cap or a strip value keeps
the nodes of its references (`refsIn_normAt`, `refsIn_normTurns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## References and lists -/

section Lists

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} (S : ℕ → Prop)

/-- **A term reads nodes of a set exactly when every reference does.** -/
theorem refsIn_iff_refs : ∀ σ : DecoSel R G, RefsIn S σ ↔ ∀ r ∈ σ.refs, S r.1
  | .lit _ => by simp [RefsIn, DecoSel.refs]
  | .ref j g b => by simp [RefsIn, DecoSel.refs]
  | .cat x y => by
      rw [RefsIn, refsIn_iff_refs x, refsIn_iff_refs y]
      simp only [DecoSel.refs, List.mem_append]
      constructor
      · rintro ⟨h1, h2⟩ r (hr | hr)
        · exact h1 r hr
        · exact h2 r hr
      · intro h
        exact ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩
  | .dupRef _ _ _ _ => by simp [RefsIn, DecoSel.refs]

/-- **A term with its members read through a map reads the nodes of the term.** -/
theorem refsIn_map_iff {G' : Type} (f : G → G') : ∀ σ : DecoSel R G, RefsIn S (σ.map f) ↔ RefsIn S σ
  | .lit _ => Iff.rfl
  | .ref _ _ _ => Iff.rfl
  | .cat x y => by
      simp only [DecoSel.map, RefsIn, refsIn_map_iff f x, refsIn_map_iff f y]
  | .dupRef _ _ _ _ => Iff.rfl

/-- A concatenation of terms reading nodes of a set reads nodes of the set. -/
theorem refsIn_catAll : ∀ l : List (DecoSel R G), (∀ x ∈ l, RefsIn S x) → RefsIn S (DecoSel.catAll l)
  | [], _ => trivial
  | x :: xs, h => ⟨h x List.mem_cons_self, refsIn_catAll xs fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- **The split of a value at its letter midpoint reads the nodes of its references** (a read cup, a read cap, a
strip value). -/
theorem refsIn_normAt (len : ℕ → ℕ) (k : ℕ) (σ : DecoSel R G) (h : RefsIn S σ) : RefsIn S (normAt len k σ) := by
  have hr := (refsIn_iff_refs S σ).mp h
  have hseg : ∀ ks : List (ℕ × Bool × G), (∀ kk ∈ ks, S kk.1) →
      (∀ x ∈ (ks.map fun kk => (DecoSel.ref kk.1 kk.2.2 (!kk.2.1) : DecoSel R G)) ++
        (ks.reverse.map fun kk => (DecoSel.ref kk.1 kk.2.2 kk.2.1 : DecoSel R G)), RefsIn S x) ∧
      (∀ x ∈ (ks.reverse.map fun kk => (DecoSel.ref kk.1 kk.2.2 kk.2.1 : DecoSel R G)) ++
        (ks.map fun kk => (DecoSel.ref kk.1 kk.2.2 (!kk.2.1) : DecoSel R G)), RefsIn S x) := by
    intro ks hks
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> rcases List.mem_append.mp hx with hx | hx <;>
      obtain ⟨kk, hk, rfl⟩ := List.mem_map.mp hx <;>
      first | exact hks kk hk | exact hks kk (List.mem_reverse.mp hk)
  have hcup : ∀ kk ∈ cupMidKeys len σ, S kk.1 := by
    intro kk hk
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hk
    exact hr r (List.mem_of_mem_take hr')
  have hcap : ∀ kk ∈ capMidKeys len σ, S kk.1 := by
    intro kk hk
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hk
    exact hr r (List.mem_of_mem_drop hr')
  unfold normAt
  split_ifs
  · exact refsIn_catAll S _ (hseg _ hcup).1
  · exact refsIn_catAll S _ (hseg _ hcap).2
  · unfold stripNorm
    split_ifs
    · exact h
    · refine ⟨(refsIn_iff_refs S _).mpr fun r hr' => ?_, (refsIn_iff_refs S _).mpr fun r hr' => ?_⟩ <;>
        rw [refs_refsCat] at hr'
      · exact hr r (List.mem_of_mem_take hr')
      · exact hr r (List.mem_of_mem_drop hr')
  · exact h

/-- **The table split by the kinds of its keys reads the nodes read by the table.** -/
theorem refsIn_normTurns (len : ℕ → ℕ) (kinds : List ℕ) (turns : List (ℕ × DecoSel R G))
    (h : ∀ off, RefsIn S ((turns.lookup off).getD (.lit []))) (off : ℕ) :
    RefsIn S (((normTurns len kinds turns).lookup off).getD (.lit [])) := by
  have h' := h off
  rw [lookup_normTurns]
  cases hl : turns.lookup off with
  | none => trivial
  | some σ =>
      rw [hl] at h'
      exact refsIn_normAt S len _ _ h'

end Lists

/-! ## The oracle of the base -/

section Base

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram) (N : ℕ → Prop)

/-- **A term typed from a left lift reads typed copies of the nodes the term reads.** -/
theorem refsIn_typedSelZ : ∀ (σ : DecoSel R₀ RT.Perms) (l : H), RefsIn N σ →
    RefsIn (TypedNodeIn H N) (typedSelZ T lo hreaders P σ l)
  | .lit _, _, _ => trivial
  | .ref j _ _, _, h => by
      refine ⟨Nat.pos_iff_ne_zero.mp (typedAddr_pos _ _), ?_⟩
      show N ((typedAddr j _ - 1) / Fintype.card H)
      rw [typedAddr_div]
      exact h
  | .cat x y, l, h => ⟨refsIn_typedSelZ x l h.1, refsIn_typedSelZ y _ h.2⟩
  | .dupRef _ _ _ _, _, _ => trivial

/-- **The typed term of the oracle table reads typed copies of the nodes read by the table.** -/
theorem refsIn_mixSel (turns : List (ℕ × DecoSel R₀ RT.Perms)) (lifts : List H) (flags : List Bool) (off : ℕ)
    (h : RefsIn N ((turns.lookup off).getD (.lit []))) :
    RefsIn (TypedNodeIn H N) (mixSel T lo hreaders P turns lifts flags off) := by
  unfold mixSel
  split
  · exact refsIn_typedSelL T lo hreaders P N _ _ h
  · exact refsIn_typedSelZ T lo hreaders P N _ _ h

/-- **The extended oracle reads the empty node or typed copies of nodes of a set** where the oracle does below the
bound and the table does. -/
theorem refsIn_oracleExt (O : ℕ → DecoSel RT RT.Perms) (nb : ℕ) (turns : List (ℕ × DecoSel R₀ RT.Perms))
    (lifts : List H) (flags : List Bool)
    (hO : ∀ off < nb, RefsIn (fun j => j = 0 ∨ TypedNodeIn H N j) (O off))
    (ht : ∀ off, RefsIn N ((turns.lookup off).getD (.lit []))) (off : ℕ) :
    RefsIn (fun j => j = 0 ∨ TypedNodeIn H N j) (oracleExt T lo hreaders P O nb turns lifts flags off) := by
  unfold oracleExt
  split_ifs with hl
  · exact hO off hl
  · exact refsIn_of_imp (fun _ h => Or.inr h) (refsIn_mixSel T lo hreaders P N turns lifts flags off (ht off))

end Base

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (P : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (val : ℕ → RT.Perms)
  (isLeaf : ℕ → Bool) (c : CExpr (C.datum f conj).signature) (N : ℕ → Prop)

/-- **The oracle of the base of the route reads the empty node or typed copies of the nodes read by its turns**
(Lemma 14.37): at the offsets of the word nodes the typed oracle of the table, above them the typed term of
the table. -/
theorem refsIn_routeOracleExt (ht : ∀ off, RefsIn N ((turns.lookup off).getD (.lit []))) (off : ℕ) :
    RefsIn (fun j => j = 0 ∨ TypedNodeIn G N j)
      (routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c off) := by
  have hv : ∀ o, RefsIn N (((turns.map fun p => (p.1, p.2.map val)).lookup o).getD (.lit [])) := by
    intro o
    have e : ((turns.map fun p => (p.1, p.2.map val)).lookup o).getD (.lit []) =
        ((turns.lookup o).getD (.lit [])).map val := by
      rw [lookup_map_snd (fun σ => σ.map val) o turns]
      cases turns.lookup o <;> rfl
    rw [e]
    exact (refsIn_map_iff N val _).mpr (ht o)
  refine refsIn_oracleExt TL (C.routeExpansion f conj rail table).letterOf hreaders₀ P N _ _ _ _ _
    (fun o _ => refsIn_tdOracleL TL _ hreaders₀ P N _ _ (fun o' => ?_) o) hv off
  exact (refsIn_map_iff N val _).mpr (ht o')

end Route

end SymPlGH.Record.Direct
