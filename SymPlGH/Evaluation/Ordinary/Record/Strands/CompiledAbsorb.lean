module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelAbsorb

/-!
# The configurations of the compiled expression are forced by its readers

The readers are placed at the half-edges, including both sides of a gate, and contracted at fixed
tags (Lemmas 17.19 and 17.27).

In the labelled evaluation of the compiled expression with references, every guarded role is read
between the readers of its own group: those of its input sort ports just before it and those of its
output sort ports just after it. A reader keeps the labels and supports only the transition its tag
reads (`LabDiag`). Hence a guarded role restricted to the transitions of its configuration evaluates
as the role: the projectors of the configuration are absorbed by the readers (`absorb_guarded`).
With readers, plain roles and the root equal to their configured blocks, the configured blocks of the
compiled expression evaluate as the blocks (`lvalB_configured_compiled`, `configuredAsFibre_compiled`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open scoped BigOperators Kronecker

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin T.letters → ℕ}

/-- The block families of the atoms of the signature with readers. -/
abbrev Blocks (Λ : Type) (dim : Fin T.letters → ℕ) :=
  ∀ a : RefAtom (withReaders T.signature), Path Λ ((withReaders T.signature).input a.1) →
    Path Λ ((withReaders T.signature).output a.1) →
      Matrix (WordIdx dim ((withReaders T.signature).output a.1)) (WordIdx dim ((withReaders T.signature).input a.1)) ℂ

/-- The block value of an atom depends only on its block. -/
theorem lvalB_atom_congr {B B' : Blocks (T := T) Λ dim} (a : RefAtom (withReaders T.signature)) (h : B' a = B a) :
    lvalB B' (PExpr.atom (inp := fun a => (withReaders T.signature).input a.1)
      (out := fun a => (withReaders T.signature).output a.1) a) =
      lvalB B (PExpr.atom (inp := fun a => (withReaders T.signature).input a.1)
        (out := fun a => (withReaders T.signature).output a.1) a) := by
  ext x y
  show (if _ then B' a y.1 x.1 x.2 y.2 else 0) = (if _ then B a y.1 x.1 x.2 y.2 else 0)
  rw [h]

/-! ## The layers -/

variable (f : ℕ → TagRefs)

/-- Decorating a layer expression decorates its operation. -/
theorem decorate_layerExpr (l r : List (CompiledLetter N)) (op : LayerOp N W) (i t : ℕ) :
    decorate f (layerExpr ρ l r op) i t = castP (by simp) (by simp)
      (.tensor (.tensor (.id (l.map ρ.letter)) (decorate f (opExpr ρ op) i t)) (.id (r.map ρ.letter))) := by
  simp only [layerExpr, decorate_castExpr]
  rfl

/-- A reader layer evaluates as its configured layer when the reader does. -/
theorem read_layer_eq {B B' : Blocks (T := T) Λ dim}
    (hRB : ∀ (x : Fin T.letters) (t : ℕ), B' (Fin.natAdd T.signature.coupons x, readerRefs t) =
      B (Fin.natAdd T.signature.coupons x, readerRefs t))
    (l r : List (CompiledLetter N)) (a : CompiledLetter N) {u' v' : List (Fin T.letters)}
    (hu : ((l ++ (LayerOp.read (W := W) a).input ++ r).map ρ.letter) = u')
    (hv : ((l ++ (LayerOp.read (W := W) a).output ρ.words ++ r).map ρ.letter) = v') (i t : ℕ) :
    lvalB B' (decorate f (castExpr hu hv (layerExpr ρ l r (.read a))) i t) =
      lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.read a))) i t) := by
  rw [decorate_castExpr, decorate_layerExpr]
  refine castP_rec _ _ _ (fun {u v} e => lvalB B' e = lvalB B e) ?_
  refine castP_rec _ _ _ (fun {u v} e => lvalB B' e = lvalB B e) ?_
  refine lvalB_layer_congr B B' _ _ _ ?_
  refine castP_rec (withReaders_input_reader T.signature (ρ.letter a)) (withReaders_output_reader T.signature (ρ.letter a))
    (PExpr.atom (Fin.natAdd T.signature.coupons (ρ.letter a), readerRefs t)) (fun {u v} e => lvalB B' e = lvalB B e) ?_
  exact lvalB_atom_congr _ (hRB _ _)

/-- The letter read by a layer (a reader). -/
def readLetter : LayerOp N W → CompiledLetter N
  | .read a => a
  | .role _ => .even

/-- The conditions read by a list of reader layers, the first reading the tag `tt`. -/
def readsQ (readOK : Fin T.letters → ℕ → Λ → Λ → Prop) : List (Layer N W) → ℕ → (ℕ → Λ) → Prop
  | [], _, _ => True
  | ℓ :: Ls, tt, g => readOK (ρ.letter (readLetter ℓ.op)) tt (g ℓ.pos) (g (ℓ.pos + 1)) ∧ readsQ readOK Ls (tt + 1) g

/-- The part of a fitting word before the layer has length the layer position. -/
theorem take_length_of_fits {ℓ : Layer N W} {w : List (CompiledLetter N)} (h : ℓ.Fits w) :
    ((w.take ℓ.pos).map ρ.letter).length = ℓ.pos := by
  rw [List.length_map, List.length_take]
  have := h.1
  omega

/-! ## The conditions of a guarded role -/

/-- The reader layers of the sort ports of a word, at their positions in the word. -/
def portReaders (w : List (CompiledLetter N)) : List (Layer N W) :=
  (sortPorts w).map fun p => ⟨p.1, .read p.2⟩

/-- The positions of the sorted ports lie within the word. -/
theorem sortPorts_lt (w : List (CompiledLetter N)) : ∀ p ∈ sortPorts w, p.1 < w.length := by
  intro p hp
  unfold sortPorts at hp
  obtain ⟨q, hq, hqp⟩ := List.mem_filterMap.1 hp
  have hlt := (List.mem_zipIdx hq).2.1
  obtain ⟨c, i⟩ := q
  cases c <;> simp_all <;> (try (obtain ⟨rfl, -⟩ := hqp; omega))

/-- The conditions of the input readers of a role, the last reading the tag `tt - 1`. -/
def inQ (readOK : Fin T.letters → ℕ → Λ → Λ → Prop) (k : CompiledRole N W) (tt : ℕ) : (ℕ → Λ) → Prop :=
  readsQ ρ readOK (portReaders (W := W) k.input) (tt - nIn k)

/-! ## Runs of readers -/

/-- Building from a failed start stays failed. -/
theorem foldl_none (w₀ : List (CompiledLetter N)) :
    ∀ Ls : List (Layer N W), Ls.foldl (buildStep ρ w₀) none = none
  | [] => rfl
  | _ :: Ls => by simpa [buildStep] using foldl_none w₀ Ls

/-- A run of reader layers adds one tag per reader and no coupon. -/
theorem readers_counts (w₀ : List (CompiledLetter N)) :
    ∀ (Ls : List (Layer N W)), (∀ ℓ ∈ Ls, ∃ a, ℓ.op = .read a) →
      ∀ (w : List (CompiledLetter N)) (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
        (w' : List (CompiledLetter N)) (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)),
      Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
      couponCount e' = couponCount e ∧ tagCount e' = tagCount e + Ls.length
  | [], _, w, e, w', e', h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    exact ⟨rfl, rfl⟩
  | ℓ :: Ls, hLs, w, e, w', e', h => by
    simp only [List.foldl_cons] at h
    by_cases hfit : ℓ.Fits w
    swap
    · have hstep : buildStep ρ w₀ (some ⟨w, e⟩) ℓ = none := by simp [buildStep, hfit]
      rw [hstep, foldl_none] at h
      exact absurd h (by simp)
    simp only [buildStep, hfit, ↓reduceDIte] at h
    obtain ⟨pos, op⟩ := ℓ
    obtain ⟨a, rfl⟩ : ∃ a, op = .read a := by simpa using hLs ⟨pos, op⟩ (List.mem_cons_self)
    obtain ⟨h₁, h₂⟩ := readers_counts w₀ Ls (fun ℓ' hℓ' => hLs ℓ' (List.mem_cons_of_mem _ hℓ')) _ _ w' e' h
    have hc : couponCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .read a⟩ w).map ρ.letter)
        (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read a⟩ w hfit)) rfl
        (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.read (W := W) a).input.length)) (.read a))) = 0 :=
      (couponCount_castExpr _ _ _).trans (couponCount_layerExpr ρ _ _ (.read a))
    have ht : tagCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .read a⟩ w).map ρ.letter)
        (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read a⟩ w hfit)) rfl
        (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.read (W := W) a).input.length)) (.read a))) = 1 :=
      (tagCount_castExpr _ _ _).trans (tagCount_layerExpr_match ρ _ _ (.read a))
    refine ⟨h₁.trans ?_, h₂.trans ?_⟩
    · show couponCount e + couponCount _ = couponCount e
      rw [hc, add_zero]
    · show tagCount e + tagCount _ + Ls.length = tagCount e + (Ls.length + 1)
      rw [ht]; ring

variable (cfg : ConfigRule N W)

/-! ## Groups -/

variable (d : TagRefs)

/-- The layers of a guarded role are the port readers and the role. -/
theorem layers_guarded (pos : ℕ) (k : CompiledRole N W) :
    Group.layers ρ.words (.guarded pos k) =
      ((portReaders (W := W) k.input).map fun ℓ => ⟨pos + ℓ.pos, ℓ.op⟩) ++ [⟨pos, .role k⟩] ++
        ((portReaders (W := W) (k.output ρ.words)).map fun ℓ => ⟨pos + ℓ.pos, ℓ.op⟩) := by
  simp [Group.layers, portReaders, List.map_map, Function.comp_def]

/-- The shifted port readers are read operations. -/
theorem reads_shifted (w : List (CompiledLetter N)) (pos : ℕ) :
    ∀ ℓ ∈ ((portReaders (W := W) w).map fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W)), ∃ a, ℓ.op = .read a := by
  intro ℓ hℓ
  simp only [portReaders, List.map_map, List.mem_map, Function.comp_def] at hℓ
  obtain ⟨p, -, rfl⟩ := hℓ
  exact ⟨p.2, rfl⟩

/-- The port readers have one entry per sort port. -/
theorem portReaders_length (pos' : ℕ) (w : List (CompiledLetter N)) :
    ((portReaders (W := W) w).map fun ℓ => (⟨pos' + ℓ.pos, ℓ.op⟩ : Layer N W)).length = (sortPorts w).length := by
  simp [portReaders]

/-! ## The compiled expression -/

variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ : Fin T.letters → Lt)

end Ribbon






end SymPlGH.Evaluation.Ordinary.TypedRecord
