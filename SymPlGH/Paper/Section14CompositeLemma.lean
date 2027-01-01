module

public import SymPlGH.Paper.Section14CompositeClosed
public import SymPlGH.Paper.Section14CompositeBodies

/-!
# Lemma 14.43 at a record (Section 14.10, Step 5, the composite)

For a closed record whose content is a box on the empty string, with the laws of the kit at the expansion, whose
sources of the nodes with discs are bounded ports and whose constructions (C1) are bounded, the disc of the root has
the properties that Lemma 14.43 states (`Record.compositeLemma`):

* the root is a disc of its family; every disc of the family is valid and its term stands in the term of the root
  at its position; the parts of its term are those its construction adds and those of the discs inside it: every
  part of `D⁺` lies in a disc of the family;
* any two positions are nested or part at a node: the discs are nested or disjoint;
* the family has fewer than twice as many discs as the composite has parts: polynomially many;
* in every disc of the family the term of every disc inside has one edge, led exactly through the wires of (a) a
  construction (C1) or (b) a construction (C2), reaching the disc through its port;
* every disc of the family has at most four colour wires and four displacement wires in its port, and every
  construction (C1) of the family is bounded;
* the composite of the root, flattened, closes, and its value times the fixed scalars `c₊` is the value `Z(D)` of the
  record: the term of the root is `D⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) (K : RecordKit) (wk : ℕ → Word) (m : ℕ)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The statement of Lemma 14.43 for the disc `Δ` of the root of a record**, with the bounds `D`, `B` of the
constructions (C1). -/
structure Record.CompositeLemma (r : Record) (root : ℕ) (D B : ℕ) (Δ : Disc Letter (Piece P)) : Prop where
  valid : Δ.Valid (plusKinds Cat r.program)
  port : Δ.port = []
  self : (Δ, []) ∈ Δ.family
  own : ∀ e ∈ Δ.family, (e.1.term (plusKinds Cat r.program)).atoms =
    e.1.ownAtoms + (e.1.children.map fun c => (c.1.term (plusKinds Cat r.program)).atoms).sum
  parts : ∀ e ∈ Δ.family, (Δ.term (plusKinds Cat r.program)).sub e.2 = some (e.1.term (plusKinds Cat r.program)) ∧
    e.1.Valid (plusKinds Cat r.program)
  nested : ∀ e ∈ Δ.family, ∀ e' ∈ Δ.family, e.2 <+: e'.2 ∨ e'.2 <+: e.2 ∨
    ∃ (q s t : List Step) (a b : Step), a ≠ b ∧ e.2 = q ++ a :: s ∧ e'.2 = q ++ b :: t
  count : Δ.family.length < 2 * (Δ.term (plusKinds Cat r.program)).atoms
  edges : ∀ e ∈ Δ.family, ∀ c ∈ e.1.children,
    (e.1.term (plusKinds Cat r.program)).sub c.2.1 = some (c.1.term (plusKinds Cat r.program)) ∧
    (e.1.term (plusKinds Cat r.program)).led (plusKinds Cat r.program) c.2.1 = c.2.2 ∧
    c.1.Valid (plusKinds Cat r.program) ∧
    ((∃ (p : Word) (lam : Option (Term Letter (Piece P))) (b : Body Letter (Piece P))
        (pre : List (Disc Letter (Piece P) ⊕ Word)),
        e.1 = .local p lam b ∧ pre ++ [.inl c.1] <+: b.items ∧ c.2.2 = pre.flatMap itemSrc) ∨
      (∃ (p X : Word) (chi : Term Letter (Piece P)), e.1 = .wrap p X chi c.1 ∧ c.2.2 = X) ∨
      c.2.2 = []) ∧
    ∃ (q r' : List Step) (t : Term Letter (Piece P)) (rest : Word), c.2.1 = q ++ r' ∧
      (e.1.term (plusKinds Cat r.program)).sub q = some t ∧ t.led (plusKinds Cat r.program) r' = c.2.2 ∧
      t.src (plusKinds Cat r.program) = c.2.2 ++ c.1.port ++ rest
  ports : ∀ e ∈ Δ.family, PortWires Cat K e.1.port
  bodies : Disc.BodiesIn D B Δ
  value : ∃ (E : OExpr P.R.signature [] []) (ps : List ℕ),
    CExpr.expandVars P.X (Cat.plusProgram r.program)
        (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)) = some (⟨[], [], E⟩, ps) ∧
      r.closedValue K root =
        r.cplus K m * P.ι (SymPlGH.Evaluation.Odd.Record.Expr.value P.R.letterDim P.R.signatureMat E () ())

variable {Cat dimE K wk m leg}

/-- **Lemma 14.43 at a record** (Section 14.10, Step 5): for a closed record whose content is a box on the empty
string, under the laws of the kit at the expansion, with no colour among the letters of the items, whose sources of
the nodes with discs are bounded ports and whose constructions (C1) of the discs of the nodes are bounded, the disc of
the root has the properties of Lemma 14.43. -/
theorem Record.compositeLemma {r : Record} (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K)
    (hS : Record.SourcesBounded Cat leg K r) {d ℓ k : ℕ} (hD : 2 ≤ d) (hB : Record.BodiesBounded Cat leg K r d ℓ k)
    (hR : ∀ s j, (Cat.wl (Cat.readoutWire s j)).length + 3 ≤ ℓ)
    {root : ℕ} (hroot : root < r.exprs.length) (hsrc : (nodeValue K r root).src = [])
    (htgt : (nodeValue K r root).tgt = []) (hsc : r.ScalarsOnce root m) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt Cat leg K r root = some Δ) :
    Record.CompositeLemma Cat K m r root (d + ℓ) (k + ℓ) Δ := by
  have hΔ' := hΔ
  rw [Record.discAt_eq] at hΔ
  obtain ⟨S, T, hL, hws, -, hin⟩ := H.typed root hroot
  obtain ⟨hv, hp, -, -⟩ := (parts_ok H hnc root hroot S T hL).1 Δ hΔ
  refine ⟨hv, ?_, by cases Δ <;> first | (rename_i lam _; cases lam <;> simp [Disc.family]) | simp [Disc.family],
    fun e _ => Disc.atoms_term (plusKinds Cat r.program) e.1, Disc.family_sub (plusKinds Cat r.program) Δ hv, fun e _ e' _ => nested_or_disjoint e.2 e'.2,
    Disc.card_family_le (plusKinds Cat r.program) Δ hv,
    fun e he c hc => Disc.edges (plusKinds Cat r.program) e.1 (Disc.family_sub (plusKinds Cat r.program) Δ hv e he).2 c hc,
    Record.familyPorts_bounded H hnc hS hroot hΔ, (Record.familyBodies_bounded hD hB hR root hroot).1 Δ hΔ,
    closedValue_eq_cplus_mul_disc H hnc hrot hroot hsrc htgt hsc hΔ'⟩
  rw [hp, discLetters, pws_ports H.pieces H.laws.dims.wl _ (fun it h => hin it (List.mem_append_left _ h)), hws, hsrc]
  rfl

end SymPlGH.Paper.Section14Composite
