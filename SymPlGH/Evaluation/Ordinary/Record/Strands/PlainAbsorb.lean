module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjectorAbsorb
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLawAbsorb

/-!
# The grade projectors of the plain roles are absorbed along their wires

See Lemmas 17.27 and 17.19.

A collected block reads the tag of the last reader of its sort wire, carried by its reference. It is read between the
grade projector of that tag on its sort input and nothing on its output (`HPlainP`). No reader sits just before it, so
the projector is absorbed along the wire: at every sort position of the current word
the evaluated prefix is fixed by the grade projector at the tag of the reference of the position (`SortFixed`).

* A layer commutes with operators by position away from its middle expression, the positions after it shifted by the
  difference of the lengths of its words (`layer_comm_out`, `role_layer_comm`).
* An atom commuting with two operators by position commutes, as a layer, with their embeddings (`layer_comm_emb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace LabelProp

open SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ}
  {A : Type} {inp out : A → List (Fin n)}
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) ℂ)

/-- **A layer commutes with operators by position away from its middle expression**: the operators agree before the
middle expression, are the identity on its two words, and agree after it, the positions after it shifted by the
difference of the lengths of its words. -/
theorem layer_comm_out (l r : List (Fin n)) {u v : List (Fin n)} (e : PExpr A inp out u v) (F F' : PosFam dim)
    (hl : ∀ k < l.length, F' k = F k) (hv : ∀ k < v.length, F' (l.length + k) = 1)
    (hu : ∀ k < u.length, F (l.length + k) = 1)
    (hr : ∀ k < r.length, F' (l.length + v.length + k) = F (l.length + u.length + k)) :
    liftPos Λ ((l ++ v) ++ r) F' * lvalB blk (.tensor (.tensor (.id l) e) (.id r)) =
      lvalB blk (.tensor (.tensor (.id l) e) (.id r)) * liftPos Λ ((l ++ u) ++ r) F := by
  rw [layer_eq_tens2, liftPos_mul_tens2, liftPos_mul_tens2, tens2_mul_liftPos, tens2_mul_liftPos]
  have e1 : (liftPos Λ l F' : Matrix (Path Λ l × WordIdx dim l) (Path Λ l × WordIdx dim l) ℂ) = liftPos Λ l F :=
    liftPos_congr l hl
  have e2 : (liftPos Λ v (PosFam.shift l.length F') : Matrix (Path Λ v × WordIdx dim v) (Path Λ v × WordIdx dim v) ℂ) =
      1 :=
    liftPos_eq_one v fun k hk => by
      simp only [PosFam.shift]
      rw [add_comm]
      exact hv k hk
  have e3 : (liftPos Λ u (PosFam.shift l.length F) : Matrix (Path Λ u × WordIdx dim u) (Path Λ u × WordIdx dim u) ℂ) =
      1 :=
    liftPos_eq_one u fun k hk => by
      simp only [PosFam.shift]
      rw [add_comm]
      exact hu k hk
  have e4 : (liftPos Λ r (PosFam.shift (l ++ v).length F') :
      Matrix (Path Λ r × WordIdx dim r) (Path Λ r × WordIdx dim r) ℂ) = liftPos Λ r (PosFam.shift (l ++ u).length F) :=
    liftPos_congr r fun k hk => by
      simp only [PosFam.shift, List.length_append]
      rw [show k + (l.length + v.length) = l.length + v.length + k by omega, hr k hk]
      congr 1
      omega
  rw [e1, e2, e3, e4, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul]

/-- **An atom commuting with two operators by position**, at label paths with common end labels, commutes with their
lifts in the labelled evaluation. -/
theorem lvalB_atom_comm (a : A) (Fo Fi : PosFam dim)
    (h : ∀ p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      blk a p q * posOp (inp a) Fi = posOp (out a) Fo * blk a p q) :
    liftPos Λ (out a) Fo * lvalB blk (PExpr.atom (inp := inp) (out := out) a) =
      lvalB blk (PExpr.atom (inp := inp) (out := out) a) * liftPos Λ (inp a) Fi := by
  classical
  ext ⟨q, j⟩ ⟨p, i⟩
  rw [liftPos_mul_apply, mul_liftPos_apply]
  show ∑ j', posOp (out a) Fo j j' * (if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then blk a p q j' i else 0) =
    ∑ i', (if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then blk a p q j i' else 0) * posOp (inp a) Fi i' i
  split_ifs with hc
  · rw [← Matrix.mul_apply, ← Matrix.mul_apply, h p q hc.1 hc.2]
  · simp

/-- **A middle expression commuting with two operators by position commutes, as a layer, with their embeddings.** -/
theorem layer_comm_emb (l r : List (Fin n)) {u v : List (Fin n)} (e : PExpr A inp out u v) (Fo Fi : PosFam dim)
    (he : liftPos Λ v Fo * lvalB blk e = lvalB blk e * liftPos Λ u Fi) :
    liftPos Λ ((l ++ v) ++ r) (PosFam.emb l.length v.length Fo) * lvalB blk (.tensor (.tensor (.id l) e) (.id r)) =
      lvalB blk (.tensor (.tensor (.id l) e) (.id r)) *
        liftPos Λ ((l ++ u) ++ r) (PosFam.emb l.length u.length Fi) := by
  rw [layer_eq_tens2, liftPos_mul_tens2, liftPos_mul_tens2, tens2_mul_liftPos, tens2_mul_liftPos]
  have hl : ∀ len (F : PosFam dim), (liftPos Λ l (PosFam.emb l.length len F) :
      Matrix (Path Λ l × WordIdx dim l) (Path Λ l × WordIdx dim l) ℂ) = 1 :=
    fun len F => liftPos_eq_one l fun k hk => by simp [PosFam.emb]; omega
  have hm : ∀ (w : List (Fin n)) (F : PosFam dim),
      (liftPos Λ w (PosFam.shift l.length (PosFam.emb l.length w.length F)) :
      Matrix (Path Λ w × WordIdx dim w) (Path Λ w × WordIdx dim w) ℂ) = liftPos Λ w F :=
    fun w F => liftPos_congr w fun k hk => by
      simp only [PosFam.shift, PosFam.emb]
      split_ifs with hk'
      · congr 1; omega
      · exfalso; omega
  have hr : ∀ (w : List (Fin n)) (F : PosFam dim), (liftPos Λ r (PosFam.shift (l ++ w).length
      (PosFam.emb l.length w.length F)) : Matrix (Path Λ r × WordIdx dim r) (Path Λ r × WordIdx dim r) ℂ) = 1 :=
    fun w F => liftPos_eq_one r fun k hk => by
      simp only [PosFam.shift, PosFam.emb, List.length_append]
      split_ifs with hk'
      · exfalso; omega
      · rfl
  rw [hl, hl, hm, hm, hr, hr, he]

end LabelProp

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open scoped BigOperators Kronecker

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin T.letters → ℕ}
  (f : ℕ → TagRefs)

/-! ## Layers away from operators by position -/

/-- **A role layer commutes with operators by position away from its role**, the positions after it shifted by the
difference of the lengths of the words of the role. -/
theorem role_layer_comm {B : Blocks (T := T) Λ dim} (k : CompiledRole N W) (l r : List (CompiledLetter N))
    {u' v' : List (Fin T.letters)}
    (hu : ((l ++ (LayerOp.role (N := N) k).input ++ r).map ρ.letter) = u')
    (hv : ((l ++ (LayerOp.role (N := N) k).output ρ.words ++ r).map ρ.letter) = v') (i t : ℕ) (F F' : PosFam dim)
    (hl : ∀ m < l.length, F' m = F m) (hvo : ∀ m < (k.output ρ.words).length, F' (l.length + m) = 1)
    (hui : ∀ m < k.input.length, F (l.length + m) = 1)
    (hr : ∀ m < r.length, F' (l.length + (k.output ρ.words).length + m) = F (l.length + k.input.length + m)) :
    liftPos Λ v' F' * lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.role k))) i t) =
      lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.role k))) i t) * liftPos Λ u' F := by
  rw [decorate_castExpr, decorate_layerExpr]
  refine castP_rec _ _ _ (fun {u v} e => liftPos Λ v F' * lvalB B e = lvalB B e * liftPos Λ u F) ?_
  refine castP_rec _ _ _ (fun {u v} e => liftPos Λ v F' * lvalB B e = lvalB B e * liftPos Λ u F) ?_
  refine layer_comm_out B (l.map ρ.letter) (r.map ρ.letter) _ F F' (by simpa using hl) (fun m hm => ?_)
    (fun m hm => ?_) (fun m hm => ?_)
  · rw [List.length_map]
    exact hvo m (by simpa [LayerOp.output] using hm)
  · rw [List.length_map]
    exact hui m (by simpa [LayerOp.input] using hm)
  · have e := hr m (by simpa using hm)
    simpa [LayerOp.output, LayerOp.input] using e

/-- **A role layer commutes with the embeddings of two operators by position its atom commutes with.** -/
theorem role_layer_comm_emb {B : Blocks (T := T) Λ dim} (k : CompiledRole N W) (l r : List (CompiledLetter N))
    {u' v' : List (Fin T.letters)}
    (hu : ((l ++ (LayerOp.role (N := N) k).input ++ r).map ρ.letter) = u')
    (hv : ((l ++ (LayerOp.role (N := N) k).output ρ.words ++ r).map ρ.letter) = v') (i t : ℕ) (Fo Fi : PosFam dim)
    (hC : ∀ p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      B (Fin.castAdd T.letters (ρ.coupon k), f i) p q *
          posOp ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))) Fi =
        posOp ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))) Fo *
          B (Fin.castAdd T.letters (ρ.coupon k), f i) p q) :
    liftPos Λ v' (PosFam.emb (l.map ρ.letter).length (k.output ρ.words).length Fo) *
        lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.role k))) i t) =
      lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.role k))) i t) *
        liftPos Λ u' (PosFam.emb (l.map ρ.letter).length k.input.length Fi) := by
  rw [decorate_castExpr, decorate_layerExpr]
  set m := (l.map ρ.letter).length
  let Q : ∀ {u v : List (Fin T.letters)}, PExpr (RefAtom (withReaders T.signature))
      (fun a => (withReaders T.signature).input a.1) (fun a => (withReaders T.signature).output a.1) u v → Prop :=
    fun {u v} e => liftPos Λ v (PosFam.emb m (k.output ρ.words).length Fo) * lvalB B e =
      lvalB B e * liftPos Λ u (PosFam.emb m k.input.length Fi)
  refine castP_rec _ _ _ Q ?_
  refine castP_rec _ _ _ Q ?_
  have hlo : (k.output ρ.words).length =
      ((LayerOp.role (N := N) (W := W) k).output ρ.words |>.map ρ.letter).length := by
    simp [LayerOp.output]
  have hli : k.input.length = ((LayerOp.role (N := N) (W := W) k).input.map ρ.letter).length := by
    simp [LayerOp.input]
  show liftPos Λ _ (PosFam.emb m (k.output ρ.words).length Fo) * lvalB B _ =
    lvalB B _ * liftPos Λ _ (PosFam.emb m k.input.length Fi)
  rw [hlo, hli]
  refine layer_comm_emb B (l.map ρ.letter) (r.map ρ.letter) _ Fo Fi ?_
  have hd : decorate f (opExpr ρ (.role k)) i t =
      castP (u' := (LayerOp.role (N := N) (W := W) k).input.map ρ.letter)
        (v' := ((LayerOp.role (N := N) (W := W) k).output ρ.words).map ρ.letter) (ρ.input_eq k) (ρ.output_eq k)
        (castP (withReaders_input_coupon T.signature (ρ.coupon k)) (withReaders_output_coupon T.signature (ρ.coupon k))
          (PExpr.atom (Fin.castAdd T.letters (ρ.coupon k), f i))) :=
    decorate_castExpr f (ρ.input_eq k) (ρ.output_eq k) (Expr.coupon (ρ.coupon k)) i t
  rw [hd]
  let Q' : ∀ {u v : List (Fin T.letters)}, PExpr (RefAtom (withReaders T.signature))
      (fun a => (withReaders T.signature).input a.1) (fun a => (withReaders T.signature).output a.1) u v → Prop :=
    fun {u v} e => liftPos Λ v Fo * lvalB B e = lvalB B e * liftPos Λ u Fi
  refine castP_rec (u' := (LayerOp.role (N := N) (W := W) k).input.map ρ.letter)
    (v' := ((LayerOp.role (N := N) (W := W) k).output ρ.words).map ρ.letter) (ρ.input_eq k) (ρ.output_eq k) _ Q' ?_
  refine castP_rec (withReaders_input_coupon T.signature (ρ.coupon k))
    (withReaders_output_coupon T.signature (ρ.coupon k)) _ Q' ?_
  exact lvalB_atom_comm B _ Fo Fi hC

/-! ## Runs of readers -/

/-- The identity concentrated at one position is the identity family. -/
theorem single_one (m : ℕ) : PosFam.single m (fun x : Fin T.letters => (1 : Matrix (Fin (dim x)) (Fin (dim x)) ℂ)) =
    (1 : PosFam dim) := by
  funext k
  simp only [PosFam.single]
  split_ifs <;> rfl

/-- The readers absorb the identity family. -/
theorem readerAbsorbs_one (B : Blocks (T := T) Λ dim) :
    ReaderAbsorbs (fun (x : Fin T.letters) (_ : ℕ) => (1 : Matrix (Fin (dim x)) (Fin (dim x)) ℂ)) B := by
  intro x t p q
  have e : PosFam.single 0 (projAt (fun (x : Fin T.letters) (_ : ℕ) => (1 : Matrix (Fin (dim x)) (Fin (dim x)) ℂ)) t) =
      (1 : PosFam dim) := single_one 0
  rw [e, posOp_one, posOp_one, Matrix.one_mul, Matrix.mul_one]
  exact ⟨rfl, rfl⟩

/-- **A run of reader layers** evaluates the configured blocks as the blocks, commutes with every operator by position
that is the identity at the positions of its readers, and, when its readers sit at distinct positions, absorbs on
both sides the projector of the tag of each reader for every family its readers absorb. -/
theorem readers_segQ {B B' : Blocks (T := T) Λ dim}
    (hRB : ∀ (x : Fin T.letters) (t : ℕ), B' (Fin.natAdd T.signature.coupons x, readerRefs t) =
      B (Fin.natAdd T.signature.coupons x, readerRefs t))
    (w₀ : List (CompiledLetter N)) :
    ∀ (Ls : List (Layer N W)), (∀ ℓ ∈ Ls, ∃ a, ℓ.op = .read a) →
      ∀ (w : List (CompiledLetter N)) (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
        (w' : List (CompiledLetter N)) (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)) (i t : ℕ),
      Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
      ∃ S : Matrix (LabelProp.Path Λ (w'.map ρ.letter) × WordIdx dim (w'.map ρ.letter))
          (LabelProp.Path Λ (w.map ρ.letter) × WordIdx dim (w.map ρ.letter)) ℂ,
        lvalB B (decorate f e' i t) = S * lvalB B (decorate f e i t) ∧
        lvalB B' (decorate f e' i t) = S * lvalB B' (decorate f e i t) ∧
        (∀ F : PosFam dim, (∀ ℓ ∈ Ls, F ℓ.pos = 1) →
          liftPos Λ (w'.map ρ.letter) F * S = S * liftPos Λ (w.map ρ.letter) F) ∧
        (∀ Q : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ, ReaderAbsorbs Q B →
          (Ls.map Layer.pos).Nodup → ∀ (m : ℕ) (hm : m < Ls.length),
            liftPos Λ (w'.map ρ.letter) (PosFam.single (Ls[m]'hm).pos (projAt Q (t + tagCount e + m))) * S = S ∧
            S * liftPos Λ (w.map ρ.letter) (PosFam.single (Ls[m]'hm).pos (projAt Q (t + tagCount e + m))) = S)
  | [], _, w, e, w', e', i, t, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    exact ⟨1, (Matrix.one_mul _).symm, (Matrix.one_mul _).symm, fun F _ => by rw [Matrix.mul_one, Matrix.one_mul],
      fun _ _ _ m hm => absurd hm (Nat.not_lt_zero m)⟩
  | ℓ :: Ls, hLs, w, e, w', e', i, t, h => by
    simp only [List.foldl_cons] at h
    by_cases hfit : ℓ.Fits w
    swap
    · have hstep : buildStep ρ w₀ (some ⟨w, e⟩) ℓ = none := by simp [buildStep, hfit]
      rw [hstep, foldl_none] at h
      exact absurd h (by simp)
    simp only [buildStep, hfit, ↓reduceDIte] at h
    obtain ⟨pos, op⟩ := ℓ
    obtain ⟨a, rfl⟩ : ∃ a, op = .read a := by simpa using hLs ⟨pos, op⟩ (List.mem_cons_self)
    obtain ⟨S, hS₁, hS₂, hS₃, hS₄⟩ := readers_segQ hRB w₀ Ls (fun ℓ' hℓ' => hLs ℓ' (List.mem_cons_of_mem _ hℓ'))
      _ _ w' e' i t h
    set X := castExpr (v' := (Layer.apply ρ.words ⟨pos, .read a⟩ w).map ρ.letter)
      (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read a⟩ w hfit)) rfl
      (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.read (W := W) a).input.length)) (.read a)) with hX
    have htX : tagCount X = 1 := by
      rw [hX]; exact (tagCount_castExpr _ _ _).trans (tagCount_layerExpr_match ρ _ _ (.read a))
    have hE := read_layer_eq ρ f hRB (w.take pos) (w.drop (pos + (LayerOp.read (W := W) a).input.length)) a
      (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read a⟩ w hfit)) rfl (i + couponCount e)
      (t + tagCount e)
    set Lr := lvalB B (decorate f X (i + couponCount e) (t + tagCount e)) with hLr
    have htt : t + tagCount (Expr.comp e X) = t + tagCount e + 1 := by
      show t + (tagCount e + tagCount X) = _
      rw [htX]; ring
    have hlayer : ∀ Q : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ, ReaderAbsorbs Q B →
        liftPos Λ ((Layer.apply ρ.words ⟨pos, .read a⟩ w).map ρ.letter)
            (PosFam.single pos (projAt Q (t + tagCount e))) * Lr = Lr ∧
          Lr * liftPos Λ (w.map ρ.letter) (PosFam.single pos (projAt Q (t + tagCount e))) = Lr := by
      intro Q hQ
      obtain ⟨hA1, hA2, -⟩ := read_layerP ρ Q f hQ (w.take pos)
        (w.drop (pos + (LayerOp.read (W := W) a).input.length)) a
        (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read a⟩ w hfit)) rfl (i + couponCount e)
        (t + tagCount e)
      rw [take_length_of_fits ρ hfit] at hA1 hA2
      exact ⟨hA1, hA2⟩
    have hcommL : ∀ F : PosFam dim, F pos = 1 →
        liftPos Λ ((Layer.apply ρ.words ⟨pos, .read a⟩ w).map ρ.letter) F * Lr =
          Lr * liftPos Λ (w.map ρ.letter) F := by
      intro F hF
      obtain ⟨-, -, hA3⟩ := read_layerP ρ (fun _ _ => 1) f (readerAbsorbs_one (T := T) (Λ := Λ) B) (w.take pos)
        (w.drop (pos + (LayerOp.read (W := W) a).input.length)) a
        (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read a⟩ w hfit)) rfl (i + couponCount e)
        (t + tagCount e)
      rw [take_length_of_fits ρ hfit] at hA3
      exact hA3 F hF
    refine ⟨S * Lr, ?_, ?_, ?_, ?_⟩
    · rw [hS₁, Matrix.mul_assoc]
      rfl
    · rw [hS₂, Matrix.mul_assoc]
      show S * (lvalB B' (decorate f X (i + couponCount e) (t + tagCount e)) * lvalB B' (decorate f e i t)) = _
      exact congrArg (S * ·) (congrArg (· * lvalB B' (decorate f e i t)) hE)
    · intro F hF
      rw [← Matrix.mul_assoc, hS₃ F (fun ℓ' hℓ' => hF ℓ' (List.mem_cons_of_mem _ hℓ')), Matrix.mul_assoc,
        hcommL F (hF _ List.mem_cons_self), Matrix.mul_assoc]
    · intro Q hQ hnd m hm
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hnm, hnd⟩ := hnd
      have hnot : ∀ ℓ' ∈ Ls, ℓ'.pos ≠ pos := fun ℓ' hℓ' he => hnm (List.mem_map.2 ⟨ℓ', hℓ', he⟩)
      rcases m with _ | m
      · obtain ⟨hL, hR⟩ := hlayer Q hQ
        have hsingle : ∀ ℓ' ∈ Ls, PosFam.single pos (projAt Q (t + tagCount e)) ℓ'.pos = 1 := by
          intro ℓ' hℓ'
          simp [PosFam.single, hnot ℓ' hℓ']
        show liftPos Λ _ (PosFam.single pos (projAt Q (t + tagCount e + 0))) * (S * Lr) = S * Lr ∧
          S * Lr * liftPos Λ _ (PosFam.single pos (projAt Q (t + tagCount e + 0))) = S * Lr
        rw [add_zero]
        constructor
        · rw [← Matrix.mul_assoc, hS₃ _ hsingle, Matrix.mul_assoc, hL]
        · rw [Matrix.mul_assoc, hR]
      · have hm' : m < Ls.length := by simpa using hm
        obtain ⟨hL, hR⟩ := hS₄ Q hQ hnd m hm'
        have ht' : t + tagCount (Expr.comp e X) + m = t + tagCount e + (m + 1) := by rw [htt]; ring
        rw [ht'] at hL hR
        have hpos : (Ls[m]'hm').pos ≠ pos := hnot _ (List.getElem_mem hm')
        show liftPos Λ _ (PosFam.single (Ls[m]'hm').pos (projAt Q (t + tagCount e + (m + 1)))) * (S * Lr) = S * Lr ∧
          S * Lr * liftPos Λ _ (PosFam.single (Ls[m]'hm').pos (projAt Q (t + tagCount e + (m + 1)))) = S * Lr
        constructor
        · rw [← Matrix.mul_assoc, hL]
        · rw [Matrix.mul_assoc, ← hcommL _ (by simp [PosFam.single, Ne.symm hpos]), ← Matrix.mul_assoc, hR]

/-- **A run of reader layers absorbs the projectors of all its readers** on both sides when it absorbs each one. -/
theorem portProj_absorb {w' w : List (Fin T.letters)}
    (Q : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ)
    (S : Matrix (LabelProp.Path Λ w' × WordIdx dim w') (LabelProp.Path Λ w × WordIdx dim w) ℂ) :
    ∀ (Ls : List (Layer N W)) (tg : ℕ → ℕ),
      (∀ (m : ℕ) (hm : m < Ls.length), liftPos Λ w' (PosFam.single (Ls[m]'hm).pos (projAt Q (tg m))) * S = S ∧
        S * liftPos Λ w (PosFam.single (Ls[m]'hm).pos (projAt Q (tg m))) = S) →
      liftPos Λ w' (portProj Q Ls tg) * S = S ∧ S * liftPos Λ w (portProj Q Ls tg) = S
  | [], _, _ => by
    show liftPos Λ w' (1 : PosFam dim) * S = S ∧ S * liftPos Λ w (1 : PosFam dim) = S
    rw [liftPos_one, liftPos_one, Matrix.one_mul, Matrix.mul_one]
    exact ⟨rfl, rfl⟩
  | ℓ :: Ls, tg, h => by
    obtain ⟨ih₁, ih₂⟩ := portProj_absorb Q S Ls (fun m => tg (m + 1)) fun m hm => h (m + 1) (by simpa using hm)
    obtain ⟨h₁, h₂⟩ : liftPos Λ w' (PosFam.single ℓ.pos (projAt Q (tg 0))) * S = S ∧
        S * liftPos Λ w (PosFam.single ℓ.pos (projAt Q (tg 0))) = S := h 0 (by simp)
    show liftPos Λ w' (PosFam.single ℓ.pos (projAt Q (tg 0)) * portProj Q Ls (fun m => tg (m + 1))) * S = S ∧
      S * liftPos Λ w (PosFam.single ℓ.pos (projAt Q (tg 0)) * portProj Q Ls (fun m => tg (m + 1))) = S
    rw [← liftPos_mul, ← liftPos_mul]
    constructor
    · rw [Matrix.mul_assoc, ih₁, h₁]
    · rw [← Matrix.mul_assoc, h₂, ih₂]

/-! ## The references after readers -/

/-- **The references after a run of reader layers**: each position read gets the tag of its reader. -/
def setReads : List (Layer N W) → List TagRef → ℕ → List TagRef
  | [], rs, _ => rs
  | ℓ :: Ls, rs, t => setReads Ls (rs.set ℓ.pos (false, t)) (t + 1)

/-- The layer references after a list of reads. -/
theorem layerRefsS_setReads (cfg : ConfigRule N W) :
    ∀ (Ls rest : List (Layer N W)), (∀ ℓ ∈ Ls, ∃ a, ℓ.op = .read a) →
      ∀ (w : List (CompiledLetter N)) (rs : List TagRef) (tt : ℕ),
        layerRefsS ρ cfg (Ls ++ rest) w rs tt = layerRefsS ρ cfg rest w (setReads Ls rs tt) (tt + Ls.length)
  | [], _, _, _, _, _ => rfl
  | ℓ :: Ls, rest, hLs, w, rs, tt => by
    obtain ⟨pos, op⟩ := ℓ
    obtain ⟨a, rfl⟩ : ∃ a, op = .read a := by simpa using hLs ⟨pos, op⟩ (List.mem_cons_self)
    show layerRefsS ρ cfg (Ls ++ rest) w (rs.set pos (false, tt)) (tt + 1) = _
    rw [layerRefsS_setReads cfg Ls rest (fun ℓ' hℓ' => hLs ℓ' (List.mem_cons_of_mem _ hℓ')) w _ (tt + 1),
      List.length_cons]
    congr 1
    ring

/-- Setting the reads preserves the length. -/
theorem setReads_length : ∀ (Ls : List (Layer N W)) (rs : List TagRef) (t : ℕ), (setReads Ls rs t).length = rs.length
  | [], _, _ => rfl
  | ℓ :: Ls, rs, t => by
    show (setReads Ls (rs.set ℓ.pos (false, t)) (t + 1)).length = _
    rw [setReads_length Ls _ _, List.length_set]

/-- Setting the reads leaves positions without a read unchanged. -/
theorem setReads_getD_of_not_mem (d : TagRef) : ∀ (Ls : List (Layer N W)) (rs : List TagRef) (t j : ℕ),
    (∀ ℓ ∈ Ls, ℓ.pos ≠ j) → (setReads Ls rs t).getD j d = rs.getD j d
  | [], _, _, _, _ => rfl
  | ℓ :: Ls, rs, t, j, h => by
    show (setReads Ls (rs.set ℓ.pos (false, t)) (t + 1)).getD j d = _
    rw [setReads_getD_of_not_mem d Ls _ _ j (fun ℓ' hℓ' => h ℓ' (List.mem_cons_of_mem _ hℓ')),
      List.getD_eq_getElem?_getD, List.getElem?_set_ne (h ℓ List.mem_cons_self), ← List.getD_eq_getElem?_getD]

/-- Setting the reads puts the new reference at each read position. -/
theorem setReads_getD_mem (d : TagRef) : ∀ (Ls : List (Layer N W)) (rs : List TagRef) (t : ℕ),
    (Ls.map Layer.pos).Nodup → ∀ (m : ℕ) (hm : m < Ls.length), (Ls[m]'hm).pos < rs.length →
      (setReads Ls rs t).getD (Ls[m]'hm).pos d = (false, t + m)
  | [], _, _, _, m, hm, _ => absurd hm (Nat.not_lt_zero m)
  | ℓ :: Ls, rs, t, hnd, m, hm, hlt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnm, hnd⟩ := hnd
    show (setReads Ls (rs.set ℓ.pos (false, t)) (t + 1)).getD _ d = _
    rcases m with _ | m
    · show (setReads Ls (rs.set ℓ.pos (false, t)) (t + 1)).getD ℓ.pos d = (false, t + 0)
      rw [setReads_getD_of_not_mem d Ls _ _ _ (fun ℓ' hℓ' he => hnm (List.mem_map.2 ⟨ℓ', hℓ', he⟩)),
        List.getD_eq_getElem?_getD]
      have hl : ℓ.pos < rs.length := hlt
      simp [List.getElem?_set_self hl]
    · have hm' : m < Ls.length := by simpa using hm
      have hlt' : (Ls[m]'hm').pos < (rs.set ℓ.pos (false, t)).length := by
        rw [List.length_set]
        exact hlt
      have e := setReads_getD_mem d Ls (rs.set ℓ.pos (false, t)) (t + 1) hnd m hm' hlt'
      show (setReads Ls (rs.set ℓ.pos (false, t)) (t + 1)).getD (Ls[m]'hm').pos d = (false, t + (m + 1))
      rw [e]
      congr 1
      ring

/-! ## Splices of lists -/

section Splice

variable {α : Type} (l mid : List α) (pos n : ℕ)

/-- The entries of a spliced list before the splice. -/
theorem splice_getElem?_left {j : ℕ} (hj : j < pos) (hpos : pos ≤ l.length) :
    (l.take pos ++ mid ++ l.drop (pos + n))[j]? = l[j]? := by
  rw [List.append_assoc, List.getElem?_append_left (by rw [List.length_take]; omega),
    List.getElem?_take_of_lt hj]

/-- The entries of a spliced list within the splice. -/
theorem splice_getElem?_mid {m : ℕ} (hm : m < mid.length) (hpos : pos ≤ l.length) :
    (l.take pos ++ mid ++ l.drop (pos + n))[pos + m]? = mid[m]? := by
  rw [List.append_assoc, List.getElem?_append_right (by rw [List.length_take]; omega),
    List.getElem?_append_left (by rw [List.length_take]; omega), List.length_take, Nat.min_eq_left hpos,
    Nat.add_sub_cancel_left]

/-- The entries of a spliced list after the splice. -/
theorem splice_getElem?_right (m : ℕ) (hpos : pos ≤ l.length) :
    (l.take pos ++ mid ++ l.drop (pos + n))[pos + mid.length + m]? = l[pos + n + m]? := by
  rw [List.append_assoc, List.getElem?_append_right (by rw [List.length_take]; omega),
    List.getElem?_append_right (by rw [List.length_take]; omega), List.getElem?_drop, List.length_take,
    Nat.min_eq_left hpos]
  congr 1
  omega

/-- The length of a spliced list. -/
theorem splice_length (hn : pos + n ≤ l.length) :
    (l.take pos ++ mid ++ l.drop (pos + n)).length = l.length - n + mid.length := by
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

end Splice

/-! ## Sort positions -/

/-- The sort letters: all letters but the lines. -/
def sortC : CompiledLetter N → Bool
  | .line _ _ => false
  | _ => true

/-- Each sorted port is a sort letter of the word at its position. -/
theorem sortPorts_mem {w : List (CompiledLetter N)} {p : ℕ × CompiledLetter N} (hp : p ∈ sortPorts w) :
    w[p.1]? = some p.2 ∧ sortC p.2 = true := by
  unfold sortPorts at hp
  obtain ⟨⟨c, i⟩, hm, hq⟩ := List.mem_filterMap.1 hp
  rw [List.mk_mem_zipIdx_iff_getElem?] at hm
  cases c with
  | line r d => exact absurd hq (by simp)
  | even =>
    obtain rfl : ((i, CompiledLetter.even) : ℕ × CompiledLetter N) = p := by simpa using hq
    exact ⟨hm, rfl⟩
  | odd o =>
    obtain rfl : ((i, CompiledLetter.odd o) : ℕ × CompiledLetter N) = p := by simpa using hq
    exact ⟨hm, rfl⟩

/-- Each sort letter of the word is a sorted port. -/
theorem mem_sortPorts_of_sortC {w : List (CompiledLetter N)} {j : ℕ} {a : CompiledLetter N} (hj : w[j]? = some a)
    (ha : sortC a = true) : (j, a) ∈ sortPorts w := by
  unfold sortPorts
  refine List.mem_filterMap.2 ⟨(a, j), List.mk_mem_zipIdx_iff_getElem?.2 hj, ?_⟩
  cases a with
  | line r d => exact absurd ha (by simp [sortC])
  | even => rfl
  | odd o => rfl

/-- The sort port of a word of lines followed by the even letter is its last letter. -/
theorem sortPorts_lines_even (l : List (LineLetter N)) :
    sortPorts (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]) = [(l.length, CompiledLetter.even)] := by
  unfold sortPorts
  dsimp only
  rw [List.zipIdx_append, List.filterMap_append, List.zipIdx_singleton,
    List.filterMap_eq_nil_iff.2 fun p hp => ?_]
  · simp
  · obtain ⟨c, i⟩ := p
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hp)
    rfl

/-- The plain roles are the line swaps and the collected blocks. -/
theorem plain_cases (k : CompiledRole N W) (hk : isPlain k = true) :
    (∃ ℓ ℓ', k = .swap ℓ ℓ') ∨ ∃ w, k = .block w := by
  cases k <;> simp_all [isPlain]

/-- The standard output configuration has one entry per output letter. -/
theorem stdConfig_out_length (k : CompiledRole N W) (inR : List TagRef) (tt : ℕ) :
    ((stdConfig ρ.words).out k inR tt).length = (k.output ρ.words).length := by
  cases k <;> simp [stdConfig, outSpec, CompiledRole.output]

/-- **A plain role reads the reference of its sort input and passes it to its sort output.** -/
theorem plain_refs (k : CompiledRole N W) (hk : isPlain k = true) (inR : List TagRef) (tt : ℕ) :
    (∀ p ∈ sortPorts k.input, ((stdConfig ρ.words).refs k inR tt).1 = inR.getD p.1 (false, 0)) ∧
      ∀ p ∈ sortPorts (k.output ρ.words),
        ((stdConfig ρ.words).out k inR tt).getD p.1 (false, 0) = ((stdConfig ρ.words).refs k inR tt).1 := by
  rcases plain_cases k hk with ⟨ℓ, ℓ', rfl⟩ | ⟨w, rfl⟩
  · have hi : sortPorts (CompiledRole.input (W := W) (.swap ℓ ℓ')) = [] := by
      simp [sortPorts, CompiledRole.input]
    have ho : sortPorts ((CompiledRole.swap (W := W) ℓ ℓ').output ρ.words) = [] := by
      simp [sortPorts, CompiledRole.output]
    rw [hi, ho]
    exact ⟨fun p hp => absurd hp List.not_mem_nil, fun p hp => absurd hp List.not_mem_nil⟩
  · have hi : sortPorts (CompiledRole.input (N := N) (W := W) (.block w)) = [(0, .even)] := by
      simp [sortPorts, CompiledRole.input]
    have ho : sortPorts ((CompiledRole.block (N := N) w).output ρ.words) = [((ρ.words w).length, .even)] :=
      sortPorts_lines_even _
    rw [hi, ho]
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [List.mem_singleton] at hp
      subst hp
      simp [stdConfig, takeRefs, plainIdx, sortIdx, hi, isPlain]
    · rw [List.mem_singleton] at hp
      subst hp
      rw [List.getD_eq_getElem?_getD]
      simp [stdConfig, takeRefs, plainIdx, sortIdx, hi, isPlain, outSpec]

/-! ## Sort positions fixed by the grade projectors -/

variable (Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ)

/-- **The grade projector at a position of a word**, at the tag of the reference of the position. -/
def refProj (rs : List TagRef) (j : ℕ) : PosFam dim :=
  PosFam.single j (projAt Pg (rs.getD j (false, 0)).2)

/-- **The sort positions of a word are fixed** by the grade projectors at the tags of their references. -/
def SortFixed (w : List (CompiledLetter N)) (rs : List TagRef) {u : List (Fin T.letters)}
    (E : Matrix (LabelProp.Path Λ (w.map ρ.letter) × WordIdx dim (w.map ρ.letter)) (LabelProp.Path Λ u × WordIdx dim u)
      ℂ) : Prop :=
  ∀ j a, w[j]? = some a → sortC a = true → liftPos Λ (w.map ρ.letter) (refProj Pg rs j) * E = E

/-- **A family absorbing the projectors of reader layers one by one** absorbs their product. -/
theorem portProj_absorb_left {w' : List (Fin T.letters)} {X : Type}
    (Q : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ)
    (S : Matrix (LabelProp.Path Λ w' × WordIdx dim w') X ℂ) :
    ∀ (Ls : List (Layer N W)) (tg : ℕ → ℕ),
      (∀ (m : ℕ) (hm : m < Ls.length), liftPos Λ w' (PosFam.single (Ls[m]'hm).pos (projAt Q (tg m))) * S = S) →
      liftPos Λ w' (portProj Q Ls tg) * S = S
  | [], _, _ => by
    show liftPos Λ w' (1 : PosFam dim) * S = S
    rw [liftPos_one, Matrix.one_mul]
  | ℓ :: Ls, tg, h => by
    show liftPos Λ w' (PosFam.single ℓ.pos (projAt Q (tg 0)) * portProj Q Ls (fun m => tg (m + 1))) * S = S
    rw [← liftPos_mul, Matrix.mul_assoc,
      portProj_absorb_left Q S Ls (fun m => tg (m + 1)) fun m hm => h (m + 1) (by simpa using hm)]
    exact h 0 (by simp)

/-- **A role layer commutes with the projector at a position away from its role**, the position after the role
shifted by the difference of the lengths of its words. -/
theorem role_layer_comm_single {B : Blocks (T := T) Λ dim} (k : CompiledRole N W) (l r : List (CompiledLetter N))
    {u' v' : List (Fin T.letters)}
    (hu : ((l ++ (LayerOp.role (N := N) k).input ++ r).map ρ.letter) = u')
    (hv : ((l ++ (LayerOp.role (N := N) k).output ρ.words ++ r).map ρ.letter) = v') (i t : ℕ) (j j' : ℕ)
    (M : ∀ x : Fin T.letters, Matrix (Fin (dim x)) (Fin (dim x)) ℂ)
    (hjj : (j < l.length ∧ j' = j) ∨
      (l.length + k.input.length ≤ j ∧ j' + k.input.length = j + (k.output ρ.words).length)) :
    liftPos Λ v' (PosFam.single j' M) * lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.role k))) i t) =
      lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.role k))) i t) * liftPos Λ u' (PosFam.single j M) := by
  refine role_layer_comm ρ f k l r hu hv i t _ _ (fun m hm => ?_) (fun m hm => ?_) (fun m hm => ?_)
    (fun m hm => ?_) <;> simp only [PosFam.single] <;>
    rcases hjj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> first | rfl | (exfalso; omega)

/-! ## Readers keep the word -/

/-- Running reads does not change the word. -/
theorem readers_word (w₀ : List (CompiledLetter N)) :
    ∀ (Ls : List (Layer N W)), (∀ ℓ ∈ Ls, ∃ a, ℓ.op = .read a) →
      ∀ (w : List (CompiledLetter N)) (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
        (w' : List (CompiledLetter N)) (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)),
      Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ → w' = w
  | [], _, w, e, w', e', h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    rfl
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
    rw [readers_word w₀ Ls (fun ℓ' hℓ' => hLs ℓ' (List.mem_cons_of_mem _ hℓ')) _ _ w' e' h]
    exact Layer.split_of_fits ⟨pos, .read a⟩ w hfit

/-- The first layer of a run that builds fits. -/
theorem fits_of_foldl (w₀ : List (CompiledLetter N)) (ℓ : Layer N W) (Ls : List (Layer N W))
    (w : List (CompiledLetter N)) (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
    {r : Σ w' : List (CompiledLetter N), Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)}
    (h : (ℓ :: Ls).foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some r) : ℓ.Fits w := by
  by_contra hfit
  have hstep : buildStep ρ w₀ (some ⟨w, e⟩) ℓ = none := by simp [buildStep, hfit]
  rw [List.foldl_cons, hstep, foldl_none] at h
  exact absurd h (by simp)

/-- The word at the input of a layer that fits. -/
theorem getElem?_of_fits (ℓ : Layer N W) (w : List (CompiledLetter N)) (h : ℓ.Fits w) {m : ℕ}
    (hm : m < ℓ.op.input.length) : w[ℓ.pos + m]? = ℓ.op.input[m]? := by
  have e := Layer.split_of_fits ℓ w h
  have hpos : ℓ.pos ≤ w.length := by have := h.1; omega
  conv_lhs => rw [← e]
  exact splice_getElem?_mid w ℓ.op.input ℓ.pos ℓ.op.input.length hm hpos

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
