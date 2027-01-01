module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LayerFibre
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLegMaps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LocalReading

/-!
# The configured maps with code legs of the atoms of the compiled expression

See Lemmas 17.27 and 17.24.

The projector of a list of ports with distinct positions is, at the position of a port, the projector of its tag
(`portProj_at`), and the identity elsewhere; so on a word it is the operator by position of a layer whose port atoms
carry these projectors (`posOp_portProj_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Ordinary CodeLegs SymPlGH.OrderedCoordinateMatrix
open scoped BigOperators Kronecker

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

namespace LabelProp

/-- **An operator by position on a word reads the family only at the letters of the word.** -/
theorem posOp_congr_at {n : ℕ} {dim : Fin n → ℕ} : ∀ (w : List (Fin n)) {F G : PosFam dim},
    (∀ (i : ℕ) (h : i < w.length), F i w[i] = G i w[i]) → posOp w F = posOp w G
  | [], _, _, _ => rfl
  | x :: w, F, G, h => by
    show F 0 x ⊗ₖ posOp w (PosFam.shift 1 F) = G 0 x ⊗ₖ posOp w (PosFam.shift 1 G)
    have h0 : F 0 x = G 0 x := h 0 (by simp)
    rw [h0, posOp_congr_at w (F := PosFam.shift 1 F) (G := PosFam.shift 1 G)
      fun i hi => h (i + 1) (by simp; omega)]

end LabelProp

namespace Ribbon

section Ports

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  {dim : Fin T.letters → ℕ} (P : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ)

/-- **At the position of a port the projector of a list of ports with distinct positions is the projector of its
tag.** -/
theorem portProj_at : ∀ (Ls : List (Layer N W)) (tg : ℕ → ℕ), (Ls.map Layer.pos).Nodup →
    ∀ (k : ℕ) (hk : k < Ls.length), portProj P Ls tg Ls[k].pos = projAt P (tg k)
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | ℓ :: Ls, tg, hnd, 0, _ => by
    rw [List.map_cons, List.nodup_cons] at hnd
    show PosFam.single ℓ.pos (projAt P (tg 0)) ℓ.pos * portProj P Ls (fun m => tg (m + 1)) ℓ.pos = _
    rw [portProj_of_not_mem P Ls _ ℓ.pos fun ℓ' hℓ' h => hnd.1 (h ▸ List.mem_map_of_mem hℓ')]
    simp [PosFam.single]
  | ℓ :: Ls, tg, hnd, k + 1, hk => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hk' : k < Ls.length := by simpa using hk
    show PosFam.single ℓ.pos (projAt P (tg 0)) Ls[k].pos * portProj P Ls (fun m => tg (m + 1)) Ls[k].pos = _
    rw [portProj_at Ls (fun m => tg (m + 1)) hnd.2 k hk']
    have hne : Ls[k].pos ≠ ℓ.pos := fun h => hnd.1 (h ▸ List.mem_map_of_mem (List.getElem_mem hk'))
    simp [PosFam.single, hne]

end Ports

section Layers

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)

/-- **The projector of a list of ports on a word is the operator by position of the layer of its ports**, whose
port at the position of the `k`-th port carries the family whose Kronecker operator is the projector of its tag. -/
theorem posOp_portProj_eq (w : List (Fin T.letters)) (Ls : List (Layer N W)) (tg : ℕ → ℕ)
    (hnd : (Ls.map Layer.pos).Nodup) (P : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
    (Q : ℕ → ∀ y : Fin T.letters, ∀ a c : J₀, Matrix (Φ.Idx (ofList σL [y]) a c) (Φ.Idx (ofList σL [y]) a c) ℂ)
    (hQ : ∀ (k : ℕ) (hk : k < Ls.length) (hw : Ls[k].pos < w.length),
      P w[Ls[k].pos] (tg k) = readerKron Φ σL w[Ls[k].pos] (Q Ls[k].pos w[Ls[k].pos])) :
    posOp w (portProj P Ls tg) = posOp w (cfgFam Φ σL (fun i => decide (i ∈ Ls.map Layer.pos)) Q 0) := by
  refine posOp_congr_at w fun i hi => ?_
  by_cases hm : i ∈ Ls.map Layer.pos
  · obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hℓ
    rw [portProj_at P Ls tg hnd k hk]
    simp only [cfgFam, Nat.zero_add, hm, decide_true, ↓reduceIte]
    exact hQ k hk hi
  · rw [portProj_of_not_mem P Ls tg i fun ℓ hℓ h => hm (h ▸ List.mem_map_of_mem hℓ)]
    simp only [cfgFam, Nat.zero_add, hm, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

end Layers

/-! ## The data with code legs of the atoms -/

section Kinds

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) (σ' : Fin T.letters → ι)

/-- **The data with code legs of an atom**: the number and the positions of its legs, the fibre family at the points
of its legs, and a ray-realized map with these legs whose fibre decomposes at the opened points with that family. -/
structure LegKind (a : RefAtom (withReaders T.signature)) where
  /-- The number of code legs. -/
  legs : ℕ
  /-- The positions of the tags read by the legs. -/
  idx : Fin legs → ℕ
  /-- The fibre family at the points of the legs. -/
  Ψ : PIdx Dp (kWord (ι := ι) legs) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ
  /-- The map with code legs. -/
  G : Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
    (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (ι := ι) legs))
  G_real : RReal G
  dec : LegDecomp C G G_real.mem Ψ

/-- **An atom without legs**: its generated map. -/
def LegKind.noLeg (a : RefAtom (withReaders T.signature))
    (g : Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (ofList (someL σ') ((withReaders T.signature).output a.1))) (hg : RReal g) : LegKind Φ C σ' a where
  legs := 0
  idx := Fin.elim0
  Ψ := fun _ b c => Φ.map ⟨g, hg.mem⟩ b c
  G := ofEquiv (Equiv.prodUnique (Index F.dim (ofList (someL σ') ((withReaders T.signature).output a.1))) Unit).symm *
    g
  G_real := hg.comp (rReal_unitR _)
  dec := legDecomp_noLeg (C := C) hg

/-- **An atom with one leg at the tag of its first reference**: a controlled tensor followed by the passage of its code
past the output word. -/
def LegKind.codeLeft (a : RefAtom (withReaders T.signature))
    (R : Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor codeLetter (ofList (someL σ') ((withReaders T.signature).output a.1)))) (hR : RReal R)
    (M : Mat F.dim (.tensor codeLetter (ofList (someL σ') ((withReaders T.signature).output a.1)))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) codeLetter)) (hM : RReal M)
    (hp : Passage C M hM.mem) : LegKind Φ C σ' a where
  legs := 1
  idx := fun _ => a.2.1.2
  Ψ := fun j b c => codeCompOf C ⟨R, hR.mem⟩ b c j.1
  G := ((1 : Mat F.dim (ofList (someL σ') ((withReaders T.signature).output a.1))
      (ofList (someL σ') ((withReaders T.signature).output a.1))) ⊗ₖ
    (ofEquiv (Equiv.prodUnique (Index F.dim (codeLetter : Word (Option ι))) Unit).symm :
      Mat F.dim codeLetter (.tensor codeLetter .empty))) * (M * R)
  G_real := (hR.comp hM).comp ((RReal.one _).kron (rReal_unitR _))
  dec := legDecomp_codeLeft (C := C) hR hM hp

/-- The number of legs of the atoms of a configured coupon: one at a port, none at the coupon. -/
@[reducible] def cfgLegsB {n : ℕ} : CfgAtom n → ℕ
  | .inl _ => 1
  | .inr _ => 0

variable (rq : ∀ y : Fin T.letters,
    Mat F.dim (ofList (someL σ') [y]) (.tensor (ofList (someL σ') [y]) (kWord (ι := ι) 1)))
  (hrq : ∀ y, RReal (rq y))
  (Qc : ∀ y : Fin T.letters, PIdx Dp (kWord (ι := ι) 1) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') [y]) b c) (Φ.Idx (ofList (someL σ') [y]) b c) ℂ)
  (hQc : ∀ y, LegDecomp C (rq y) (hrq y).mem (Qc y))

/-- The fibre families of the atoms of a configured coupon: the controlled projector at a port, the coupon. -/
def cfgΨB (u v : List (Fin T.letters)) (g : Mat F.dim (ofList (someL σ') u) (ofList (someL σ') v)) (hg : RReal g) :
    ∀ k : CfgAtom T.letters, PIdx Dp (kWord (ι := ι) (cfgLegsB k)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') (cfgOut v k)) b c) (Φ.Idx (ofList (someL σ') (cfgInp u k)) b c) ℂ
  | .inl (_, y) => Qc y
  | .inr _ => fun _ b c => Φ.map ⟨g, hg.mem⟩ b c

/-- The maps with code legs of the atoms of a configured coupon. -/
def cfgGB (u v : List (Fin T.letters)) (g : Mat F.dim (ofList (someL σ') u) (ofList (someL σ') v)) :
    ∀ k : CfgAtom T.letters, Mat F.dim (ofList (someL σ') (cfgInp u k))
      (.tensor (ofList (someL σ') (cfgOut v k)) (kWord (ι := ι) (cfgLegsB k)))
  | .inl (_, y) => rq y
  | .inr _ => ofEquiv (Equiv.prodUnique (Index F.dim (ofList (someL σ') v)) Unit).symm * g

include hrq in
/-- The configured generators with code legs are real. -/
theorem cfgGB_real (u v : List (Fin T.letters)) (g : Mat F.dim (ofList (someL σ') u) (ofList (someL σ') v))
    (hg : RReal g) : ∀ k, RReal (cfgGB σ' rq u v g k)
  | .inl (_, y) => hrq y
  | .inr _ => hg.comp (rReal_unitR _)

include hrq hQc in
/-- The configured generators decompose into code legs. -/
theorem cfgGB_dec (u v : List (Fin T.letters)) (g : Mat F.dim (ofList (someL σ') u) (ofList (someL σ') v))
    (hg : RReal g) :
    ∀ k, LegDecomp C (cfgGB σ' rq u v g k) (cfgGB_real σ' rq hrq u v g hg k).mem (cfgΨB Φ σ' Qc u v g hg k)
  | .inl (_, y) => hQc y
  | .inr _ => legDecomp_noLeg (C := C) hg

/-- **A configured coupon**: the routed map of its configured expression, with the legs of its ports. -/
def LegKind.guarded {O : CodeOps F} (hO : OpsLiteral C O) (a : RefAtom (withReaders T.signature))
    (pIn pOut : ℕ → Bool) (idxB : ∀ k : CfgAtom T.letters, Fin (cfgLegsB k) → ℕ)
    (g : Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (ofList (someL σ') ((withReaders T.signature).output a.1))) (hg : RReal g) : LegKind Φ C σ' a where
  legs := legCountP cfgLegsB
    (cfgExpr ((withReaders T.signature).input a.1) ((withReaders T.signature).output a.1) pIn pOut)
  idx := posIdx cfgLegsB idxB
    (cfgExpr ((withReaders T.signature).input a.1) ((withReaders T.signature).output a.1) pIn pOut)
  Ψ := fvalL Φ (cfgΨB Φ σ' Qc _ _ g hg)
    (cfgExpr ((withReaders T.signature).input a.1) ((withReaders T.signature).output a.1) pIn pOut)
  G := Classical.choose (routed_exists (C := C) Φ (cfgΨB Φ σ' Qc _ _ g hg) hO (cfgGB σ' rq _ _ g)
    (cfgGB_real σ' rq hrq _ _ g hg) (cfgGB_dec Φ C σ' rq hrq Qc hQc _ _ g hg)
    (cfgExpr ((withReaders T.signature).input a.1) ((withReaders T.signature).output a.1) pIn pOut))
  G_real := Classical.choose (Classical.choose_spec (routed_exists (C := C) Φ (cfgΨB Φ σ' Qc _ _ g hg) hO
    (cfgGB σ' rq _ _ g) (cfgGB_real σ' rq hrq _ _ g hg) (cfgGB_dec Φ C σ' rq hrq Qc hQc _ _ g hg)
    (cfgExpr ((withReaders T.signature).input a.1) ((withReaders T.signature).output a.1) pIn pOut)))
  dec := Classical.choose_spec (Classical.choose_spec (routed_exists (C := C) Φ (cfgΨB Φ σ' Qc _ _ g hg) hO
    (cfgGB σ' rq _ _ g) (cfgGB_real σ' rq hrq _ _ g hg) (cfgGB_dec Φ C σ' rq hrq Qc hQc _ _ g hg)
    (cfgExpr ((withReaders T.signature).input a.1) ((withReaders T.signature).output a.1) pIn pOut)))

end Kinds

/-! ## The ports of the roles -/

section PortFacts

variable {N : ℕ} {W : Type}

/-- In a list without duplicates the index of an entry is its position. -/
theorem idxOf_getElem_of_nodup {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) {k : ℕ} (hk : k < l.length) :
    l.idxOf l[k] = k := by
  have hlt : l.idxOf l[k] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hk)
  exact (h.getElem_inj_iff (hi := hlt) (hj := hk)).mp (List.getElem_idxOf hlt)

/-- **A sort port of a word** sits at a position of the word, at a letter which is not a line. -/
theorem sortPorts_spec (w : List (CompiledLetter N)) (p : ℕ × CompiledLetter N) (hp : p ∈ sortPorts w) :
    ∃ h : p.1 < w.length, w[p.1] = p.2 ∧ ∀ r d, p.2 ≠ .line r d := by
  unfold sortPorts at hp
  obtain ⟨⟨c, i⟩, hq, hqp⟩ := List.mem_filterMap.1 hp
  obtain ⟨hlt, hc⟩ := List.mem_zipIdx' hq
  cases c with
  | line r d => simp at hqp
  | even =>
    simp only [Option.some.injEq] at hqp
    subst hqp
    exact ⟨hlt, hc.symm, fun r d h => by cases h⟩
  | odd o =>
    simp only [Option.some.injEq] at hqp
    subst hqp
    exact ⟨hlt, hc.symm, fun r d h => by cases h⟩

/-- The positions of the sorted ports are distinct. -/
theorem sortPorts_fst_nodup (w : List (CompiledLetter N)) : ((sortPorts w).map Prod.fst).Nodup := by
  refine (sortPorts_fst_sublist w.zipIdx).nodup ?_
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

/-- The positions of the port readers are the positions of the sorted ports. -/
theorem portReaders_map_pos (w : List (CompiledLetter N)) :
    (portReaders (W := W) w).map Layer.pos = (sortPorts w).map Prod.fst := by
  simp [portReaders, List.map_map, Function.comp_def]

end PortFacts

/-! ## The configured data with code legs -/

section Cfg

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) (σ' : Fin T.letters → ι)
  (rq : ∀ y : Fin T.letters, Mat F.dim (ofList (someL σ') [y]) (.tensor (ofList (someL σ') [y]) (kWord (ι := ι) 1)))
  (hrq : ∀ y, RReal (rq y))
  (Qc : ∀ y : Fin T.letters, PIdx Dp (kWord (ι := ι) 1) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') [y]) b c) (Φ.Idx (ofList (someL σ') [y]) b c) ℂ)
  (hQc : ∀ y, LegDecomp C (rq y) (hrq y).mem (Qc y)) {O : CodeOps F} (hO : OpsLiteral C O)
  (gC : ∀ a : RefAtom (withReaders T.signature),
    Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (ofList (someL σ') ((withReaders T.signature).output a.1)))
  (hgC : ∀ a, RReal (gC a))
  (rd : ∀ a : RefAtom (withReaders T.signature),
    Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor codeLetter (ofList (someL σ') ((withReaders T.signature).output a.1))))
  (hrd : ∀ a, RReal (rd a))
  (pass : ∀ a : RefAtom (withReaders T.signature),
    Mat F.dim (.tensor codeLetter (ofList (someL σ') ((withReaders T.signature).output a.1)))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) codeLetter))
  (hpass : ∀ a, RReal (pass a)) (hP : ∀ a, Passage C (pass a) (hpass a).mem)

/-- The input ports of a role: the positions of the sort letters of its input word. -/
def cfgPortIn (k : CompiledRole N W) (i : ℕ) : Bool := decide (i ∈ (sortPorts k.input).map Prod.fst)

/-- The output ports of a role, read from the position `m` on. -/
def cfgPortOut (k : CompiledRole N W) (m j : ℕ) : Bool :=
  decide (m ≤ j ∧ j - m ∈ (sortPorts (k.output ρ.words)).map Prod.fst)

/-- The positions of the tags read by the ports of a configured coupon: the input ports read the references from
the first on, the output ports read them after the input ports. -/
def cfgIdxB (k : CompiledRole N W) (refs : TagRefs) (m : ℕ) : ∀ a : CfgAtom T.letters, Fin (cfgLegsB a) → ℕ
  | .inl (j, _), _ => if j < m then refIdxTag refs (((sortPorts k.input).map Prod.fst).idxOf j)
      else refIdxTag refs (nIn k + ((sortPorts (k.output ρ.words)).map Prod.fst).idxOf (j - m))
  | .inr _, i => i.elim0

/-- The configured index at an earlier input position. -/
theorem cfgIdxB_inl_lt (k : CompiledRole N W) (refs : TagRefs) {m j : ℕ} (h : j < m) (y : Fin T.letters)
    (i : Fin 1) : cfgIdxB ρ k refs m (.inl (j, y)) i = refIdxTag refs (((sortPorts k.input).map Prod.fst).idxOf j) := by
  simp [cfgIdxB, h]

/-- The configured index at a later input position. -/
theorem cfgIdxB_inl_ge (k : CompiledRole N W) (refs : TagRefs) {m j : ℕ} (h : ¬ j < m) (y : Fin T.letters)
    (i : Fin 1) : cfgIdxB ρ k refs m (.inl (j, y)) i =
      refIdxTag refs (nIn k + ((sortPorts (k.output ρ.words)).map Prod.fst).idxOf (j - m)) := by
  simp [cfgIdxB, h]

/-- **The configured data with code legs of an atom**: a reader is its controlled tensor followed by the passage of
its code, a guarded role (a line exchange among them) is its configured coupon, a collected block is configured by
the controlled projector of its sort input alone, and the root is its generated map. -/
def cfgKind (a : RefAtom (withReaders T.signature)) : LegKind Φ C σ' a :=
  if h : a.1.val < T.signature.coupons then
    if isGuardedRole (roleOf ⟨a.1.val, h⟩) then
      LegKind.guarded Φ C σ' rq hrq Qc hQc hO a (cfgPortIn (roleOf ⟨a.1.val, h⟩))
        (cfgPortOut ρ (roleOf ⟨a.1.val, h⟩) ((withReaders T.signature).input a.1).length)
        (cfgIdxB ρ (roleOf ⟨a.1.val, h⟩) a.2 ((withReaders T.signature).input a.1).length) (gC a) (hgC a)
    else if isPlain (roleOf ⟨a.1.val, h⟩) then
      LegKind.guarded Φ C σ' rq hrq Qc hQc hO a (cfgPortIn (roleOf ⟨a.1.val, h⟩)) (fun _ => false)
        (cfgIdxB ρ (roleOf ⟨a.1.val, h⟩) a.2 ((withReaders T.signature).input a.1).length) (gC a) (hgC a)
    else LegKind.noLeg Φ C σ' a (gC a) (hgC a)
  else LegKind.codeLeft Φ C σ' a (rd a) (hrd a) (pass a) (hpass a) (hP a)

/-- A plain role is not guarded. -/
theorem isGuardedRole_of_isPlain (k : CompiledRole N W) (hk : isPlain k = true) : isGuardedRole k = false := by
  cases k <;> simp_all [isPlain, isGuardedRole]

/-! ### The configured family at the tags -/

include ρ in
/-- The input word of the coupon of a role. -/
theorem input_coupon_eq (hcov : ∀ c, ρ.coupon (roleOf c) = c) (c : Fin T.signature.coupons) :
    (withReaders T.signature).input (Fin.castAdd T.letters c) = (roleOf c).input.map ρ.letter := by
  have h := ρ.input_eq (roleOf c)
  rw [hcov c] at h
  rw [withReaders_input_coupon]
  exact h

include ρ in
/-- The output word of the coupon of a role. -/
theorem output_coupon_eq (hcov : ∀ c, ρ.coupon (roleOf c) = c) (c : Fin T.signature.coupons) :
    (withReaders T.signature).output (Fin.castAdd T.letters c) = ((roleOf c).output ρ.words).map ρ.letter := by
  have h := ρ.output_eq (roleOf c)
  rw [hcov c] at h
  rw [withReaders_output_coupon]
  exact h

/-- **The letter of a word at a sort port is a sort letter.** -/
theorem isSortT_port {w : List (CompiledLetter N)} {u : List (Fin T.letters)} (hu : u = w.map ρ.letter)
    (p : ℕ × CompiledLetter N) (hp : p ∈ sortPorts w) (hlt : p.1 < u.length) : IsSortT ρ u[p.1] := by
  obtain ⟨hw, hwp, hnl⟩ := sortPorts_spec w p hp
  subst hu
  have e : (w.map ρ.letter)[p.1] = ρ.letter p.2 := by rw [List.getElem_map, hwp]
  rw [e]
  intro ℓ hℓ
  exact hnl ℓ.1 ℓ.2 (ρ.letter_injective hℓ).symm

variable {d : ℕ} [NeZero d] (e : Fin d ≃ Fin Dp) {kt : ℕ} (z : Fin kt → Fin d)
  (Pj : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)

/-- **The projector of the input readers of a guarded or a plain role** is the operator by position of the input layer
of its configured coupon, at the points of the tags of its references. -/
theorem posOp_inProj_cfg
    (hPj : ∀ y t, IsSortT ρ y → Pj y t = readerKron Φ (someL σ') y (Qc y (tagPointAt ι e z fun _ : Fin 1 => t)))
    (hcov : ∀ c, ρ.coupon (roleOf c) = c) (c : Fin T.signature.coupons)
    (hg : isGuardedRole (roleOf c) = true ∨ isPlain (roleOf c) = true) (r : TagRefs) :
    posOp ((withReaders T.signature).input (Fin.castAdd T.letters c))
        (inProj roleOf Φ (someL σ') Pj Pj (Fin.castAdd T.letters c, r)) =
      posOp ((withReaders T.signature).input (Fin.castAdd T.letters c))
        (cfgFam Φ (someL σ') (cfgPortIn (roleOf c)) (fun m y => Qc y (tagPointAt ι e z
          (cfgIdxB ρ (roleOf c) r ((withReaders T.signature).input (Fin.castAdd T.letters c)).length
            (.inl (m, y))))) 0) := by
  have hI : inProj roleOf Φ (someL σ') Pj Pj (Fin.castAdd T.letters c, r) =
      portProj Pj (portReaders (W := W) (roleOf c).input) (refIdxTag r) := by
    rcases hg with hg | hg
    · simp only [inProj, Fin.addCases_left, hg, ↓reduceIte, roleProj_self]
    · simp only [inProj, Fin.addCases_left, isGuardedRole_of_isPlain _ hg, hg, Bool.false_eq_true, ↓reduceIte]
  have hport : cfgPortIn (roleOf c) = fun i => decide (i ∈ (portReaders (W := W) (roleOf c).input).map Layer.pos) := by
    funext i
    rw [portReaders_map_pos]
    rfl
  rw [hI, hport]
  refine posOp_portProj_eq Φ (someL σ') _ _ (refIdxTag r)
    (by rw [portReaders_map_pos]; exact sortPorts_fst_nodup _) Pj _ fun j hj hw => ?_
  have hj' : j < (sortPorts (roleOf c).input).length := by simpa [portReaders] using hj
  have hpos : (portReaders (W := W) (roleOf c).input)[j].pos = (sortPorts (roleOf c).input)[j].1 := by
    simp [portReaders]
  have hidx : ((sortPorts (roleOf c).input).map Prod.fst).idxOf (sortPorts (roleOf c).input)[j].1 = j := by
    have h := idxOf_getElem_of_nodup (sortPorts_fst_nodup (roleOf c).input) (k := j) (by simpa using hj')
    simpa using h
  have key : ∀ (m : ℕ) (hm : m < ((withReaders T.signature).input (Fin.castAdd T.letters c)).length),
      m = (sortPorts (roleOf c).input)[j].1 →
        IsSortT ρ ((withReaders T.signature).input (Fin.castAdd T.letters c))[m] := by
    intro m hm h
    subst h
    exact isSortT_port ρ (input_coupon_eq ρ roleOf hcov c) _ (List.getElem_mem hj') hm
  rw [hPj _ _ (key _ hw hpos)]
  congr 3
  funext i
  rw [cfgIdxB_inl_lt ρ (roleOf c) r hw, hpos, hidx]

/-- **The projector of the output readers of a guarded role** is the operator by position of the output layer of
its configured coupon, at the points of the tags of its references. -/
theorem posOp_outProj_cfg
    (hPj : ∀ y t, IsSortT ρ y → Pj y t = readerKron Φ (someL σ') y (Qc y (tagPointAt ι e z fun _ : Fin 1 => t)))
    (hcov : ∀ c, ρ.coupon (roleOf c) = c) (c : Fin T.signature.coupons) (hg : isGuardedRole (roleOf c) = true)
    (r : TagRefs) :
    posOp ((withReaders T.signature).output (Fin.castAdd T.letters c))
        (outProj ρ roleOf Φ (someL σ') Pj Pj (Fin.castAdd T.letters c, r)) =
      posOp ((withReaders T.signature).output (Fin.castAdd T.letters c))
        (cfgFam Φ (someL σ')
          (cfgPortOut ρ (roleOf c) ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
          (fun m y => Qc y (tagPointAt ι e z (cfgIdxB ρ (roleOf c) r
            ((withReaders T.signature).input (Fin.castAdd T.letters c)).length (.inl (m, y)))))
          ((withReaders T.signature).input (Fin.castAdd T.letters c)).length) := by
  set U := ((withReaders T.signature).input (Fin.castAdd T.letters c)).length
  set Q : ℕ → ∀ y : Fin T.letters, ∀ b c' : J₀,
      Matrix (Φ.Idx (ofList (someL σ') [y]) b c') (Φ.Idx (ofList (someL σ') [y]) b c') ℂ :=
    fun m y => Qc y (tagPointAt ι e z (cfgIdxB ρ (roleOf c) r U (.inl (m, y))))
  have hO' : outProj ρ roleOf Φ (someL σ') Pj Pj (Fin.castAdd T.letters c, r) =
      portProj Pj (portReaders (W := W) ((roleOf c).output ρ.words)) (fun j => refIdxTag r (nIn (roleOf c) + j)) := by
    simp only [outProj, Fin.addCases_left, hg, ↓reduceIte, roleProj_self]
  have hfam : cfgFam Φ (someL σ') (cfgPortOut ρ (roleOf c) U) Q U =
      cfgFam Φ (someL σ') (fun i => decide (i ∈ (portReaders (W := W) ((roleOf c).output ρ.words)).map Layer.pos))
        (fun i y => Q (U + i) y) 0 := by
    funext i y
    simp only [cfgFam, cfgPortOut, portReaders_map_pos, Nat.zero_add, Nat.le_add_right, true_and,
      Nat.add_sub_cancel_left]
  rw [hO', hfam]
  refine posOp_portProj_eq Φ (someL σ') _ _ _
    (by rw [portReaders_map_pos]; exact sortPorts_fst_nodup _) Pj _ fun j hj hw => ?_
  have hj' : j < (sortPorts ((roleOf c).output ρ.words)).length := by simpa [portReaders] using hj
  have hpos : (portReaders (W := W) ((roleOf c).output ρ.words))[j].pos =
      (sortPorts ((roleOf c).output ρ.words))[j].1 := by
    simp [portReaders]
  have hidx : ((sortPorts ((roleOf c).output ρ.words)).map Prod.fst).idxOf
      (sortPorts ((roleOf c).output ρ.words))[j].1 = j := by
    have h := idxOf_getElem_of_nodup (sortPorts_fst_nodup ((roleOf c).output ρ.words)) (k := j) (by simpa using hj')
    simpa using h
  have key : ∀ (m : ℕ) (hm : m < ((withReaders T.signature).output (Fin.castAdd T.letters c)).length),
      m = (sortPorts ((roleOf c).output ρ.words))[j].1 →
        IsSortT ρ ((withReaders T.signature).output (Fin.castAdd T.letters c))[m] := by
    intro m hm h
    subst h
    exact isSortT_port ρ (output_coupon_eq ρ roleOf hcov c) _ (List.getElem_mem hj') hm
  rw [hPj _ _ (key _ hw hpos)]
  congr 3
  funext i
  rw [cfgIdxB_inl_ge ρ (roleOf c) r (by omega), Nat.add_sub_cancel_left, hpos, hidx]

omit [DecidableEq J₀] in
/-- The identity at the ports of a configured coupon. -/
def cfgOneB (u v : List (Fin T.letters)) : ∀ k : CfgAtom T.letters, ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') (cfgOut v k)) b c) (Φ.Idx (ofList (someL σ') (cfgInp u k)) b c) ℂ
  | .inl (_, _) => fun _ _ => 1
  | .inr _ => fun _ _ => 0

/-- **The configured family of a guarded coupon at the tags of its references** is its block between the projectors
of the readers of its group (`cfgFamily`), for a family of label blocks that is the fibre of its generated map at the
coupon (`hgen`). Every port of the configured coupon reads the controlled projector of its letter at the point of its
tag. The code legs route only grade points, so the tags here are grade points and at the counit too this projector
is the grade projector of the tag: the grade projectors are the projectors `Pj`. -/
theorem guarded_cfgFamily
    (hPj : ∀ y t, IsSortT ρ y → Pj y t = readerKron Φ (someL σ') y (Qc y (tagPointAt ι e z fun _ : Fin 1 => t)))
    (hcov : ∀ c, ρ.coupon (roleOf c) = c)
    (fam : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (c : Fin T.signature.coupons) (hg : isGuardedRole (roleOf c) = true) (r : TagRefs)
    (hgen : ∀ b c' : J₀, fam (Fin.castAdd T.letters c, r) b c' =
      Φ.map ⟨gC (Fin.castAdd T.letters c, r), (hgC (Fin.castAdd T.letters c, r)).mem⟩ b c') :
    (LegKind.guarded Φ C σ' rq hrq Qc hQc hO (Fin.castAdd T.letters c, r) (cfgPortIn (roleOf c))
        (cfgPortOut ρ (roleOf c) ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
        (cfgIdxB ρ (roleOf c) r ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
        (gC (Fin.castAdd T.letters c, r))
        (hgC (Fin.castAdd T.letters c, r))).Ψ
        (tagPointAt ι e z (LegKind.guarded Φ C σ' rq hrq Qc hQc hO (Fin.castAdd T.letters c, r) (cfgPortIn (roleOf c))
          (cfgPortOut ρ (roleOf c) ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
          (cfgIdxB ρ (roleOf c) r ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
          (gC (Fin.castAdd T.letters c, r))
          (hgC (Fin.castAdd T.letters c, r))).idx) =
      cfgFamily ρ roleOf Φ (someL σ') Pj Pj fam (Fin.castAdd T.letters c, r) := by
  set u := (withReaders T.signature).input (Fin.castAdd T.letters c)
  set v := (withReaders T.signature).output (Fin.castAdd T.letters c)
  set E := cfgExpr u v (cfgPortIn (roleOf c)) (cfgPortOut ρ (roleOf c) u.length)
  set tagOf : ∀ k' : CfgAtom T.letters, PIdx Dp (kWord (ι := ι) (cfgLegsB k')) :=
    fun k' => tagPointAt ι e z (cfgIdxB ρ (roleOf c) r u.length k')
  have hocc : tagPointAt ι e z (posIdx cfgLegsB (cfgIdxB ρ (roleOf c) r u.length) E) = occIdx cfgLegsB tagOf E :=
    (occIdx_eq_kIdx cfgLegsB (fun s => e ((List.ofFn z).getD s 0)) (cfgIdxB ρ (roleOf c) r u.length) tagOf
      (fun _ => rfl) E).symm
  funext b c'
  show fvalL Φ (cfgΨB Φ σ' Qc u v (gC (Fin.castAdd T.letters c, r)) (hgC (Fin.castAdd T.letters c, r))) E
      (tagPointAt ι e z (posIdx cfgLegsB (cfgIdxB ρ (roleOf c) r u.length) E)) b c' = _
  rw [hocc,
    fvalL_occ Φ (cfgΨB Φ σ' Qc u v (gC (Fin.castAdd T.letters c, r)) (hgC (Fin.castAdd T.letters c, r))) tagOf E,
    fval_cfgExpr Φ (someL σ') (fun m y => Qc y (tagOf (.inl (m, y))))
      (fun k' => cfgΨB Φ σ' Qc u v (gC (Fin.castAdd T.letters c, r)) (hgC (Fin.castAdd T.letters c, r)) k' (tagOf k'))
      (cfgOneB Φ σ' u v) (cfgPortIn (roleOf c))
      (cfgPortOut ρ (roleOf c) u.length) (fun _ _ => rfl) (fun _ _ => rfl) b c']
  show _ = projFamily Φ (someL σ') (outProj ρ roleOf Φ (someL σ') Pj Pj) (inProj roleOf Φ (someL σ') Pj Pj)
    fam (Fin.castAdd T.letters c, r) b c'
  simp only [projFamily]
  rw [posOp_outProj_cfg ρ roleOf Φ σ' Qc e z Pj hPj hcov c hg r,
    posOp_inProj_cfg ρ roleOf Φ σ' Qc e z Pj hPj hcov c (Or.inl hg) r, hgen]
  simp only [Matrix.mul_assoc]
  rfl

/-- **The configured family of a plain coupon at the tag of its reference** is its block after the grade projector of
its sort input (`cfgFamily`), for a family of label blocks that is the fibre of its generated map at the coupon
(`hgen`). The port of its sort input reads the controlled projector of its letter at the point of the tag it carries;
its output has no port. -/
theorem plain_cfgFamily
    (hPj : ∀ y t, IsSortT ρ y → Pj y t = readerKron Φ (someL σ') y (Qc y (tagPointAt ι e z fun _ : Fin 1 => t)))
    (hcov : ∀ c, ρ.coupon (roleOf c) = c)
    (fam : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (c : Fin T.signature.coupons) (hp : isPlain (roleOf c) = true) (r : TagRefs)
    (hgen : ∀ b c' : J₀, fam (Fin.castAdd T.letters c, r) b c' =
      Φ.map ⟨gC (Fin.castAdd T.letters c, r), (hgC (Fin.castAdd T.letters c, r)).mem⟩ b c') :
    (LegKind.guarded Φ C σ' rq hrq Qc hQc hO (Fin.castAdd T.letters c, r) (cfgPortIn (roleOf c)) (fun _ => false)
        (cfgIdxB ρ (roleOf c) r ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
        (gC (Fin.castAdd T.letters c, r))
        (hgC (Fin.castAdd T.letters c, r))).Ψ
        (tagPointAt ι e z (LegKind.guarded Φ C σ' rq hrq Qc hQc hO (Fin.castAdd T.letters c, r) (cfgPortIn (roleOf c))
          (fun _ => false)
          (cfgIdxB ρ (roleOf c) r ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
          (gC (Fin.castAdd T.letters c, r))
          (hgC (Fin.castAdd T.letters c, r))).idx) =
      cfgFamily ρ roleOf Φ (someL σ') Pj Pj fam (Fin.castAdd T.letters c, r) := by
  set u := (withReaders T.signature).input (Fin.castAdd T.letters c)
  set v := (withReaders T.signature).output (Fin.castAdd T.letters c)
  set E := cfgExpr u v (cfgPortIn (roleOf c)) (fun _ => false)
  set tagOf : ∀ k' : CfgAtom T.letters, PIdx Dp (kWord (ι := ι) (cfgLegsB k')) :=
    fun k' => tagPointAt ι e z (cfgIdxB ρ (roleOf c) r u.length k')
  have hocc : tagPointAt ι e z (posIdx cfgLegsB (cfgIdxB ρ (roleOf c) r u.length) E) = occIdx cfgLegsB tagOf E :=
    (occIdx_eq_kIdx cfgLegsB (fun s => e ((List.ofFn z).getD s 0)) (cfgIdxB ρ (roleOf c) r u.length) tagOf
      (fun _ => rfl) E).symm
  have hO1 : ∀ (Q : ℕ → ∀ y : Fin T.letters, ∀ b c' : J₀,
      Matrix (Φ.Idx (ofList (someL σ') [y]) b c') (Φ.Idx (ofList (someL σ') [y]) b c') ℂ) (m : ℕ),
      cfgFam Φ (someL σ') (fun _ => false) Q m = 1 := fun Q m => by
    funext i y
    simp [cfgFam]
  have hO2 : outProj ρ roleOf Φ (someL σ') Pj Pj (Fin.castAdd T.letters c, r) = 1 := by
    simp only [outProj, Fin.addCases_left, isGuardedRole_of_isPlain _ hp, Bool.false_eq_true, ↓reduceIte]
  funext b c'
  show fvalL Φ (cfgΨB Φ σ' Qc u v (gC (Fin.castAdd T.letters c, r)) (hgC (Fin.castAdd T.letters c, r))) E
      (tagPointAt ι e z (posIdx cfgLegsB (cfgIdxB ρ (roleOf c) r u.length) E)) b c' = _
  rw [hocc,
    fvalL_occ Φ (cfgΨB Φ σ' Qc u v (gC (Fin.castAdd T.letters c, r)) (hgC (Fin.castAdd T.letters c, r))) tagOf E,
    fval_cfgExpr Φ (someL σ') (fun m y => Qc y (tagOf (.inl (m, y))))
      (fun k' => cfgΨB Φ σ' Qc u v (gC (Fin.castAdd T.letters c, r)) (hgC (Fin.castAdd T.letters c, r)) k' (tagOf k'))
      (cfgOneB Φ σ' u v) (cfgPortIn (roleOf c)) (fun _ => false) (fun _ _ => rfl) (fun _ _ => rfl) b c']
  show _ = projFamily Φ (someL σ') (outProj ρ roleOf Φ (someL σ') Pj Pj) (inProj roleOf Φ (someL σ') Pj Pj)
    fam (Fin.castAdd T.letters c, r) b c'
  simp only [projFamily]
  rw [hO2, posOp_inProj_cfg ρ roleOf Φ σ' Qc e z Pj hPj hcov c (Or.inr hp) r, hgen, hO1]
  simp only [Matrix.mul_assoc]
  rfl

/-- **The configured data with code legs of every atom, read at the points of the tags of its references, is the
family configured by the reader projectors** (`cfgFamily`) from a family of label blocks of the atoms: at a reader the
code component of its controlled tensor at the point of its tag is its block in the family (`hrdc`), at a guarded role
the configured coupon is its block between the projectors of its readers, and at any other coupon it is its block,
the family being the fibre of the generated maps at the coupons (`hgen`). The tags are grade points, so the grade
projectors read at the counit are the projectors `Pj` of the tags (`guarded_cfgFamily`). -/
theorem cfgKind_cfgFamily
    (hPj : ∀ y t, IsSortT ρ y → Pj y t = readerKron Φ (someL σ') y (Qc y (tagPointAt ι e z fun _ : Fin 1 => t)))
    (hcov : ∀ c, ρ.coupon (roleOf c) = c)
    (fam : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (hgen : ∀ (c : Fin T.signature.coupons) (r : TagRefs) (b c' : J₀), fam (Fin.castAdd T.letters c, r) b c' =
      Φ.map ⟨gC (Fin.castAdd T.letters c, r), (hgC (Fin.castAdd T.letters c, r)).mem⟩ b c')
    (hrdc : ∀ (x : Fin T.letters) (r : TagRefs) (b c : J₀),
      codeCompOf C ⟨rd (Fin.natAdd T.signature.coupons x, r), (hrd (Fin.natAdd T.signature.coupons x, r)).mem⟩ b c
        (e ((List.ofFn z).getD r.1.2 0)) = fam (Fin.natAdd T.signature.coupons x, r) b c)
    (a : RefAtom (withReaders T.signature)) :
    (cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP a).Ψ
        (tagPointAt ι e z (cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP a).idx) =
      cfgFamily ρ roleOf Φ (someL σ') Pj Pj fam a := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    have h : (Fin.castAdd T.letters c).val < T.signature.coupons := by simp
    have hc : (⟨(Fin.castAdd T.letters c).val, h⟩ : Fin T.signature.coupons) = c := Fin.ext (by simp)
    by_cases hg : isGuardedRole (roleOf c) = true
    · have hk : cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP (Fin.castAdd T.letters c, r) =
          LegKind.guarded Φ C σ' rq hrq Qc hQc hO (Fin.castAdd T.letters c, r) (cfgPortIn (roleOf c))
            (cfgPortOut ρ (roleOf c) ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
            (cfgIdxB ρ (roleOf c) r ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
            (gC (Fin.castAdd T.letters c, r)) (hgC (Fin.castAdd T.letters c, r)) := by
        simp only [cfgKind, h, ↓reduceDIte, hc, hg, ↓reduceIte]
      rw [hk]
      exact guarded_cfgFamily ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC e z Pj hPj hcov fam c hg r (hgen c r)
    · by_cases hp : isPlain (roleOf c) = true
      · have hk : cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP (Fin.castAdd T.letters c, r) =
            LegKind.guarded Φ C σ' rq hrq Qc hQc hO (Fin.castAdd T.letters c, r) (cfgPortIn (roleOf c)) (fun _ => false)
              (cfgIdxB ρ (roleOf c) r ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
              (gC (Fin.castAdd T.letters c, r)) (hgC (Fin.castAdd T.letters c, r)) := by
          simp only [cfgKind, h, ↓reduceDIte, hc, hg, hp, Bool.false_eq_true, ↓reduceIte]
        rw [hk]
        exact plain_cfgFamily ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC e z Pj hPj hcov fam c hp r (hgen c r)
      · have hk : cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP (Fin.castAdd T.letters c, r) =
            LegKind.noLeg Φ C σ' (Fin.castAdd T.letters c, r) (gC (Fin.castAdd T.letters c, r))
              (hgC (Fin.castAdd T.letters c, r)) := by
          simp only [cfgKind, h, ↓reduceDIte, hc, hg, hp, Bool.false_eq_true, ↓reduceIte]
        rw [hk, cfgFamily_unguarded ρ roleOf Φ (someL σ') Pj Pj _ c
          (Bool.or_eq_false_iff.2 ⟨by simpa using hg, by simpa using hp⟩) r]
        funext b c'
        exact (hgen c r b c').symm
  | right x =>
    have h : ¬ (Fin.natAdd T.signature.coupons x).val < T.signature.coupons := by simp
    have hk : cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP
        (Fin.natAdd T.signature.coupons x, r) =
        LegKind.codeLeft Φ C σ' (Fin.natAdd T.signature.coupons x, r) (rd (Fin.natAdd T.signature.coupons x, r))
          (hrd (Fin.natAdd T.signature.coupons x, r)) (pass (Fin.natAdd T.signature.coupons x, r))
          (hpass (Fin.natAdd T.signature.coupons x, r)) (hP (Fin.natAdd T.signature.coupons x, r)) := by
      simp only [cfgKind, h, ↓reduceDIte]
    rw [hk, cfgFamily_reader ρ roleOf Φ (someL σ') Pj Pj _ x r]
    funext b c'
    exact hrdc x r b c'

end Cfg

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
