module

public import SymPlGH.Even.Direct.TermMember

/-!
# The term tables of the word nodes at the route

Lemmas 14.36 and 14.37, with the quotient lemma of Lemma 12.4, at the typed
datum, read at the lifts (Lemma 13.25).

At every word node of the walk, read at a token, the terms of its input and output at the tuples of the domain are
given (`TermNodeData`, `TermNodeFacts`): the program of the data of the token reads their annotated tokens, they have
the letters of the input and output words, and at any four tuples of the domain the fourth of which combines the first
three, the four pruned terms are keyed jointly (`Par4`). Then the atoms of the terms at every tuple of the domain are
the atoms at the reference tuple (`atoms_node_eq`), read from the left lifts of the two words (`termPbAt_node`), and the
labels at a tuple are those of the terms at the tuple (`termLabAt_node`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok)

/-! ## Lists of blocks -/

section Lists

/-- **An entry of a flattened list of blocks**: the entry `j` of the block `p`, after the entries of the blocks before
it. -/
theorem getD_flatMap_range_blocks {α : Type} (f : ℕ → List α) {N p j : ℕ} (hp : p < N) (hj : j < (f p).length) (d : α) :
    ((List.range N).flatMap f).getD (((List.range p).map fun i => (f i).length).sum + j) d = (f p).getD j d := by
  obtain ⟨m, rfl⟩ : ∃ m, N = p + 1 + m := ⟨N - (p + 1), by omega⟩
  rw [List.range_add (n := p + 1) (m := m), List.flatMap_append, List.range_succ, List.flatMap_append,
    List.getD_append _ _ _ _ (by simp only [List.length_append, List.length_flatMap, List.flatMap_singleton]; omega)]
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_flatMap]; exact Nat.le_add_right _ _)]
  simp only [List.length_flatMap, List.flatMap_singleton, Nat.add_sub_cancel_left]

end Lists

/-! ## The nodes of the walk at the tokens -/

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) {Context : Type} {bits : BitEncoding Context} {q r : ℕ}
  (arity : Context → ℕ) (st : Context → ℕ × ℕ → H × Fin R₀.letters) (tw : Context → ℕ → H)
  (P : Context → DecoProgram) (Γ : Context → Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : (x : Context) → (Fin (arity x) → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (D₀ : (x : Context) → (Fin (arity x) → Fin q) → DecoReading R₀) (κ : Context → ℕ → H)
  (𝔻 : (x : Context) → (Fin (arity x) → Fin q) → Prop)
  (visP : Program ((Context × List (Fin q)) × ℕ) (H × List (Tok RT × (H × H)) × List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (aToksBits RT H) (aToksBits RT H))))
  (tabP : Program Context (List (H × H)) bits (liftTableBits H))
  (lensP : Program Context (List ℕ) bits (listBitEncoding NB))


/-- **The data of a word node at a token** (for Lemma 12.4): its right lift, its expansion, and the
terms of its input and of
its output at the tuples. -/
structure TermNodeData (x : Context) where
  ρ : H
  E : Σ u v, OExpr R₀.signature u v
  σin : (Fin (arity x) → Fin q) → DecoSel RT RT.Perms
  σout : (Fin (arity x) → Fin q) → DecoSel RT RT.Perms

/-- **The facts of a word node at a token** on the domain: the program of the data of the token reads the annotated
tokens of its two terms, which have no slot of a duplication and have the letters of the input and the output words,
and at four tuples of the domain the fourth of which combines the first three the four pruned terms are keyed jointly
at the left lifts of the two words. -/
structure TermNodeFacts (x : Context) (p : ℕ) (nd : TermNodeData arity x) : Prop where
  vis : ∀ z, 𝔻 x z → visP.run ((x, List.ofFn z), p) =
    (nd.ρ, encTyped T untyped (tabP.run x) (nd.σin z), encTyped T untyped (tabP.run x) (nd.σout z))
  noDupIn : ∀ z, 𝔻 x z → NoDupRef (nd.σin z)
  noDupOut : ∀ z, 𝔻 x z → NoDupRef (nd.σout z)
  letIn : ∀ z, 𝔻 x z → (untypeSel readers untyped hun (DecoSel.den (typedDecoProgram T lo tl (P x))
    (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σin z))).map Sigma.fst =
      nd.E.1
  letOut : ∀ z, 𝔻 x z → (untypeSel readers untyped hun (DecoSel.den (typedDecoProgram T lo tl (P x))
    (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σout z))).map Sigma.fst =
      nd.E.2.1
  parIn : ∀ zs : Fin 4 → Fin (arity x) → Fin q, (∀ w, 𝔻 x (zs w)) → (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
    Par4 lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (fun w => pv x (zs w)) (fun w => D₀ x (zs w)) untyped hcount
      (κ x) (leftLift T.σ nd.E.1 nd.ρ) (fun w => pruneSel (typedDecoProgram T lo tl (P x)) (nd.σin (zs w)))
  parOut : ∀ zs : Fin 4 → Fin (arity x) → Fin q, (∀ w, 𝔻 x (zs w)) → (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
    Par4 lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (fun w => pv x (zs w)) (fun w => D₀ x (zs w)) untyped hcount
      (κ x) (leftLift T.σ nd.E.2.1 nd.ρ) (fun w => pruneSel (typedDecoProgram T lo tl (P x)) (nd.σout (zs w)))

variable {arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP}

/-- The typed program of a context. -/
local notation "PT" x:max => typedDecoProgram T lo tl (P x)
set_option quotPrecheck false in
/-- The typed reading of a tuple. -/
local notation "DZ" x:max z:max => tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)

variable (htab : ∀ x z, TabReads T untyped (typedDecoProgram T lo tl (P x))
    (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (tabP.run x))
  (hlens : ∀ x a, (lensP.run x).getD a 0 = (typedDecoProgram T lo tl (P x)).len a)

include htab in
/-- **The left lift of a term with the letters of a word** is the left lift of the word. -/
theorem termTokPerm_lift {x : Context} {z : Fin (arity x) → Fin q} {σ : DecoSel RT RT.Perms} (hn : NoDupRef σ)
    {u : List (Fin R₀.letters)}
    (hl : (untypeSel readers untyped hun (DecoSel.den (PT x) (DZ x z) σ)).map Sigma.fst = u)
    (ρ : H) : (termTokPerm T untyped (tabP.run x) σ)⁻¹ * ρ = leftLift T.σ u ρ := by
  rw [termTokPerm, listPerm_encTyped T untyped (PT x) (DZ x z) (htab x z) σ hn,
    selPerm_eq_map T readers untyped hun, hl]
  rfl

include htab in
/-- **The atoms of the two terms of a word node at a tuple of the domain**, read from the left lifts of the two
words. -/
theorem termPbAt_node {x : Context} {p : ℕ} {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd)
    {z : Fin (arity x) → Fin q} (hz : 𝔻 x z) :
    termPbAt T untyped visP tabP lensP x (List.ofFn z) p =
      (nd.ρ, atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin z),
        atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout z)) := by
  simp only [termPbAt, hf.vis z hz, toksPre_encTyped,
    termTokPerm_lift lo tl loT hτ untyped hcount hun htab (hf.noDupIn z hz) (hf.letIn z hz),
    termTokPerm_lift lo tl loT hτ untyped hcount hun htab (hf.noDupOut z hz) (hf.letOut z hz)]

include htab in
/-- **The labels of the atoms of the two terms of a word node at a tuple of the domain.** -/
theorem termLabAt_node {r : ℕ} (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
    (memLabProgram : Program (Context × (((ℕ × Bool) × H) × (RT.Perms × H))) (Fin r)
      (prodBitEncoding bits (memDataBits RT H)) (finBitEncoding r))
    {x : Context} {p : ℕ} {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd)
    {z : Fin (arity x) → Fin q} (hz : 𝔻 x z) :
    termLabAt T readers hreaders untyped hun slotVal visP tabP lensP memLabProgram x (List.ofFn z) p =
      labelsFrom T readers hreaders untyped hun slotVal (fun d => memLabProgram.run (x, d)) (tabP.run x) (lensP.run x)
          (leftLift T.σ nd.E.1 nd.ρ) (nd.σin z) ++
        labelsFrom T readers hreaders untyped hun slotVal (fun d => memLabProgram.run (x, d)) (tabP.run x) (lensP.run x)
          (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout z) := by
  simp only [termLabAt, hf.vis z hz, toksLab_encTyped,
    termTokPerm_lift lo tl loT hτ untyped hcount hun htab (hf.noDupIn z hz) (hf.letIn z hz),
    termTokPerm_lift lo tl loT hτ untyped hcount hun htab (hf.noDupOut z hz) (hf.letOut z hz)]

include htab hlens in
/-- **The atoms of the two terms of a word node are the same at all tuples of the domain** (from the four terms at
`(z, z', z', z)`, keyed jointly). -/
theorem atoms_node_eq {x : Context} {p : ℕ} {nd : TermNodeData arity x}
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd)
    {z z' : Fin (arity x) → Fin q} (hz : 𝔻 x z) (hz' : 𝔻 x z') :
    atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin z') =
        atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin z) ∧
      atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout z') =
        atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout z) := by
  let zs : Fin 4 → Fin (arity x) → Fin q := ![z, z', z', z]
  have hD : ∀ w, 𝔻 x (zs w) := fun w => by fin_cases w <;> assumption
  have hop3 : ∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i) := fun i => (hop.malTsev.2 (z i) (z' i)).symm
  have hta : ∀ w, TabReads T untyped (PT x) (tdReading ((fun w => D₀ x (zs w)) w) loT untyped hcount
      (fun h => ((fun w => pv x (zs w)) w h).left) (P x) act (κ x)) (tabP.run x) := fun w => htab x (zs w)
  have e₁ := Par4.atomsFrom_eq lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (fun w => pv x (zs w))
    (fun w => D₀ x (zs w)) untyped hcount (κ x) (tabP.run x) (lensP.run x) (hf.parIn zs hD hop3) hta 1
  have e₂ := Par4.atomsFrom_eq lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (fun w => pv x (zs w))
    (fun w => D₀ x (zs w)) untyped hcount (κ x) (tabP.run x) (lensP.run x) (hf.parOut zs hD hop3) hta 1
  simp only [zs, Matrix.cons_val_one, Matrix.cons_val_zero] at e₁ e₂
  rw [atomsFrom_pruneSel lo tl untyped (P := P x) (tabP.run x) (lensP.run x) (hlens x) (htab x z')
      _ (hf.noDupIn z' hz'),
    atomsFrom_pruneSel lo tl untyped (P := P x) (tabP.run x) (lensP.run x) (hlens x) (htab x z) _ (hf.noDupIn z hz)]
    at e₁
  rw [atomsFrom_pruneSel lo tl untyped (P := P x) (tabP.run x) (lensP.run x) (hlens x) (htab x z')
      _ (hf.noDupOut z' hz'),
    atomsFrom_pruneSel lo tl untyped (P := P x) (tabP.run x) (lensP.run x) (hlens x) (htab x z) _
      (hf.noDupOut z hz)] at e₂
  exact ⟨e₁, e₂⟩

end Nodes

end SymPlGH.Record.Direct
