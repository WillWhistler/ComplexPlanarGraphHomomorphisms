module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjectorLayers
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledAbsorb

/-!
# The reader projectors of the compiled expression and their readers

The readers are placed at the half-edges, including both sides of a gate; at a fixed fibre label the projectors
are $P_g,L_i,R_j$, and the product is the identity on the indicated corner and zero elsewhere; contraction at fixed
tags (Lemmas 17.19 and 17.27).

Every reader read at the `t`-th tag has a projector `P x t` on the coordinates of its letter `x`, which
its block absorbs on both sides (`ReaderAbsorbs`, Lemma 17.27: the reader is the identity on its corner).
A reader layer absorbs the projector of its tag at its position and commutes with every operator by
position that is the identity there (`read_layerP`); a role layer whose configured block is its block
between two operators by position is the layer between those operators at its position (`role_layerP`).
A guarded role is read between the projectors of the readers of its group (`HRoleP`: the projectors of
its input sort ports at the tags of its input readers, of its output sort ports at the tags of its output
readers); the counit, whose letter carries no centre class, is read between the grade projectors `Pg` of
its tags (`roleProj`). The fold of these hypotheses along the compiled expression is in `PlainFold`.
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
  (P Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ)

/-- The projectors of the tag `t` on the letters. -/
def projAt (t : ℕ) : ∀ x : Fin T.letters, Matrix (Fin (dim x)) (Fin (dim x)) ℂ := fun x => P x t

/-- **The projectors of a list of reader layers** at their positions, the `m`-th reading the tag `tg m`. -/
def portProj : List (Layer N W) → (ℕ → ℕ) → PosFam dim
  | [], _ => 1
  | ℓ :: Ls, tg => PosFam.single ℓ.pos (projAt P (tg 0)) * portProj Ls (fun m => tg (m + 1))

/-- The port projection depends only on the tags of the layers. -/
theorem portProj_congr : ∀ (Ls : List (Layer N W)) {tg tg' : ℕ → ℕ}, (∀ m < Ls.length, tg m = tg' m) →
    portProj P Ls tg = portProj P Ls tg'
  | [], _, _, _ => rfl
  | ℓ :: Ls, tg, tg', h => by
    show PosFam.single ℓ.pos (projAt P (tg 0)) * portProj P Ls (fun m => tg (m + 1)) =
      PosFam.single ℓ.pos (projAt P (tg' 0)) * portProj P Ls (fun m => tg' (m + 1))
    rw [h 0 (by simp), portProj_congr Ls (fun m hm => h (m + 1) (by simp; omega))]

/-- The port projection is the identity at positions without a layer. -/
theorem portProj_of_not_mem : ∀ (Ls : List (Layer N W)) (tg : ℕ → ℕ) (k : ℕ), (∀ ℓ ∈ Ls, ℓ.pos ≠ k) →
    portProj P Ls tg k = 1
  | [], _, _, _ => rfl
  | ℓ :: Ls, tg, k, h => by
    show PosFam.single ℓ.pos (projAt P (tg 0)) k * portProj P Ls (fun m => tg (m + 1)) k = 1
    rw [portProj_of_not_mem Ls _ k (fun ℓ' hℓ' => h ℓ' (List.mem_cons_of_mem _ hℓ'))]
    simp [PosFam.single, Ne.symm (h ℓ List.mem_cons_self)]

/-- Embedding position families is multiplicative. -/
theorem posEmb_mul (m len : ℕ) (F G : PosFam dim) :
    PosFam.emb m len (F * G) = PosFam.emb m len F * PosFam.emb m len G := by
  funext k
  simp only [PosFam.emb, Pi.mul_apply]
  split_ifs <;> simp

/-- The projectors of reader layers beside a prefix of length `m` are those of the shifted layers. -/
theorem emb_portProj (m len : ℕ) : ∀ (Ls : List (Layer N W)) (tg : ℕ → ℕ), (∀ ℓ ∈ Ls, ℓ.pos < len) →
    PosFam.emb m len (portProj P Ls tg) = portProj P (Ls.map fun ℓ => ⟨m + ℓ.pos, ℓ.op⟩) tg
  | [], _, _ => by
    funext k
    simp only [PosFam.emb, portProj, List.map_nil]
    split_ifs <;> rfl
  | ℓ :: Ls, tg, h => by
    show PosFam.emb m len (PosFam.single ℓ.pos (projAt P (tg 0)) * portProj P Ls (fun m => tg (m + 1))) =
      PosFam.single (m + ℓ.pos) (projAt P (tg 0)) *
        portProj P (Ls.map fun ℓ => ⟨m + ℓ.pos, ℓ.op⟩) (fun m => tg (m + 1))
    rw [posEmb_mul, emb_portProj m len Ls _ (fun ℓ' hℓ' => h ℓ' (List.mem_cons_of_mem _ hℓ'))]
    congr 1
    have hl := h ℓ List.mem_cons_self
    funext k
    simp only [PosFam.emb, PosFam.single]
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; omega)

/-! ## The readers -/

/-- **The readers absorb their projectors**: the block of the reader of the letter `x` at the `t`-th tag
absorbs the projector `P x t` on both sides (Lemma 17.27). -/
def ReaderAbsorbs (B : Blocks (T := T) Λ dim) : Prop :=
  ∀ (x : Fin T.letters) (t : ℕ) p q,
    posOp ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)) (PosFam.single 0 (projAt P t)) *
        B (Fin.natAdd T.signature.coupons x, readerRefs t) p q = B (Fin.natAdd T.signature.coupons x, readerRefs t) p q ∧
      B (Fin.natAdd T.signature.coupons x, readerRefs t) p q *
          posOp ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)) (PosFam.single 0 (projAt P t)) =
        B (Fin.natAdd T.signature.coupons x, readerRefs t) p q

variable (f : ℕ → TagRefs)

/-- Absorption of projectors on both sides passes along transports of the words. -/
theorem lvalB_castP_absorb {B : Blocks (T := T) Λ dim} (F : PosFam dim) {u u' v v' : List (Fin T.letters)}
    (hu : u = u') (hv : v = v') (e : PExpr (RefAtom (withReaders T.signature))
      (fun a => (withReaders T.signature).input a.1) (fun a => (withReaders T.signature).output a.1) u v)
    (h : liftPos Λ v F * lvalB B e = lvalB B e ∧ lvalB B e * liftPos Λ u F = lvalB B e) :
    liftPos Λ v' F * lvalB B (castP hu hv e) = lvalB B (castP hu hv e) ∧
      lvalB B (castP hu hv e) * liftPos Λ u' F = lvalB B (castP hu hv e) := by
  subst hu; subst hv; exact h

/-- The block value of a projected reader between identities. -/
theorem read_midP {B : Blocks (T := T) Λ dim} (hB : ReaderAbsorbs P B) (a : CompiledLetter N) (i t : ℕ) :
    liftPos Λ (((LayerOp.read (W := W) a).output ρ.words).map ρ.letter) (PosFam.single 0 (projAt P t)) *
          lvalB B (decorate f (opExpr ρ (.read a)) i t) =
        lvalB B (decorate f (opExpr ρ (.read a)) i t) ∧
      lvalB B (decorate f (opExpr ρ (.read a)) i t) *
          liftPos Λ ((LayerOp.read (W := W) a).input.map ρ.letter) (PosFam.single 0 (projAt P t)) =
        lvalB B (decorate f (opExpr ρ (.read a)) i t) :=
  lvalB_castP_absorb (B := B) (PosFam.single 0 (projAt P t))
    (u' := (LayerOp.read (W := W) a).input.map ρ.letter)
    (v' := ((LayerOp.read (W := W) a).output ρ.words).map ρ.letter)
    (withReaders_input_reader T.signature (ρ.letter a)) (withReaders_output_reader T.signature (ρ.letter a))
    (PExpr.atom (Fin.natAdd T.signature.coupons (ρ.letter a), readerRefs t))
    ⟨lvalB_atom_absorb_left B _ _ fun p q => (hB _ t p q).1,
      lvalB_atom_absorb_right B _ _ fun p q => (hB _ t p q).2⟩

/-- **A reader layer** absorbs the projector of its tag at its position, on both sides, and commutes
with every operator by position that is the identity at its position. -/
theorem read_layerP {B : Blocks (T := T) Λ dim} (hB : ReaderAbsorbs P B) (l r : List (CompiledLetter N))
    (a : CompiledLetter N) {u' v' : List (Fin T.letters)}
    (hu : ((l ++ (LayerOp.read (W := W) a).input ++ r).map ρ.letter) = u')
    (hv : ((l ++ (LayerOp.read (W := W) a).output ρ.words ++ r).map ρ.letter) = v') (i t : ℕ) :
    liftPos Λ v' (PosFam.single (l.map ρ.letter).length (projAt P t)) *
          lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.read a))) i t) =
        lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.read a))) i t) ∧
      lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.read a))) i t) *
          liftPos Λ u' (PosFam.single (l.map ρ.letter).length (projAt P t)) =
        lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.read a))) i t) ∧
      ∀ F : PosFam dim, F (l.map ρ.letter).length = 1 →
        liftPos Λ v' F * lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.read a))) i t) =
          lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.read a))) i t) * liftPos Λ u' F := by
  rw [decorate_castExpr, decorate_layerExpr]
  set m := (l.map ρ.letter).length
  let Prop3 : ∀ {u v : List (Fin T.letters)}, PExpr (RefAtom (withReaders T.signature))
      (fun a => (withReaders T.signature).input a.1) (fun a => (withReaders T.signature).output a.1) u v → Prop :=
    fun {u v} e => liftPos Λ v (PosFam.single m (projAt P t)) * lvalB B e = lvalB B e ∧
      lvalB B e * liftPos Λ u (PosFam.single m (projAt P t)) = lvalB B e ∧
      ∀ F : PosFam dim, F m = 1 → liftPos Λ v F * lvalB B e = lvalB B e * liftPos Λ u F
  refine castP_rec _ _ _ Prop3 ?_
  refine castP_rec _ _ _ Prop3 ?_
  obtain ⟨h1, h2⟩ := read_midP ρ P f hB a i t
  refine ⟨layer_absorb_left B (l.map ρ.letter) (r.map ρ.letter) (by simp [LayerOp.output]) _ _ h1,
    layer_absorb_right B (l.map ρ.letter) (r.map ρ.letter) (by simp [LayerOp.input]) _ _ h2, fun F hF => ?_⟩
  exact layer_comm B (l.map ρ.letter) (r.map ρ.letter) _ F (fun k hk => by
    have : k = 0 := by simpa [LayerOp.output] using hk
    subst this
    exact hF)

/-- **A role layer**: when the configured role is the role between two operators by position, the
configured layer is the layer between those operators at its position. -/
theorem role_layerP {B B' : Blocks (T := T) Λ dim} (k : CompiledRole N W) (l r : List (CompiledLetter N))
    {u' v' : List (Fin T.letters)}
    (hu : ((l ++ (LayerOp.role (N := N) k).input ++ r).map ρ.letter) = u')
    (hv : ((l ++ (LayerOp.role (N := N) k).output ρ.words ++ r).map ρ.letter) = v') (i t : ℕ) (Fo Fi : PosFam dim)
    (hB : ∀ p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      B' (Fin.castAdd T.letters (ρ.coupon k), f i) p q =
        posOp ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))) Fo *
          B (Fin.castAdd T.letters (ρ.coupon k), f i) p q *
            posOp ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))) Fi) :
    lvalB B' (decorate f (castExpr hu hv (layerExpr ρ l r (.role k))) i t) =
      liftPos Λ v' (PosFam.emb (l.map ρ.letter).length (k.output ρ.words).length Fo) *
        lvalB B (decorate f (castExpr hu hv (layerExpr ρ l r (.role k))) i t) *
          liftPos Λ u' (PosFam.emb (l.map ρ.letter).length k.input.length Fi) := by
  rw [decorate_castExpr, decorate_layerExpr]
  set m := (l.map ρ.letter).length
  let Q : ∀ {u v : List (Fin T.letters)}, PExpr (RefAtom (withReaders T.signature))
      (fun a => (withReaders T.signature).input a.1) (fun a => (withReaders T.signature).output a.1) u v → Prop :=
    fun {u v} e => lvalB B' e = liftPos Λ v (PosFam.emb m (k.output ρ.words).length Fo) * lvalB B e *
      liftPos Λ u (PosFam.emb m k.input.length Fi)
  refine castP_rec _ _ _ Q ?_
  refine castP_rec _ _ _ Q ?_
  have hlo : (k.output ρ.words).length = ((LayerOp.role (N := N) (W := W) k).output ρ.words |>.map ρ.letter).length := by
    simp [LayerOp.output]
  have hli : k.input.length = ((LayerOp.role (N := N) (W := W) k).input.map ρ.letter).length := by
    simp [LayerOp.input]
  show lvalB B' _ = liftPos Λ _ (PosFam.emb m (k.output ρ.words).length Fo) * lvalB B _ *
    liftPos Λ _ (PosFam.emb m k.input.length Fi)
  rw [hlo, hli]
  refine layer_posOp B B' (l.map ρ.letter) (r.map ρ.letter) _ Fo Fi ?_
  have hd : decorate f (opExpr ρ (.role k)) i t =
      castP (u' := (LayerOp.role (N := N) (W := W) k).input.map ρ.letter)
        (v' := ((LayerOp.role (N := N) (W := W) k).output ρ.words).map ρ.letter) (ρ.input_eq k) (ρ.output_eq k)
        (castP (withReaders_input_coupon T.signature (ρ.coupon k)) (withReaders_output_coupon T.signature (ρ.coupon k))
          (PExpr.atom (Fin.castAdd T.letters (ρ.coupon k), f i))) :=
    decorate_castExpr f (ρ.input_eq k) (ρ.output_eq k) (Expr.coupon (ρ.coupon k)) i t
  rw [hd]
  let Q' : ∀ {u v : List (Fin T.letters)}, PExpr (RefAtom (withReaders T.signature))
      (fun a => (withReaders T.signature).input a.1) (fun a => (withReaders T.signature).output a.1) u v → Prop :=
    fun {u v} e => lvalB B' e = liftPos Λ v Fo * lvalB B e * liftPos Λ u Fi
  refine castP_rec (u' := (LayerOp.role (N := N) (W := W) k).input.map ρ.letter)
    (v' := ((LayerOp.role (N := N) (W := W) k).output ρ.words).map ρ.letter) (ρ.input_eq k) (ρ.output_eq k) _ Q' ?_
  refine castP_rec (withReaders_input_coupon T.signature (ρ.coupon k)) (withReaders_output_coupon T.signature (ρ.coupon k))
    _ Q' ?_
  exact lvalB_atom_posOp B B' _ Fo Fi hB

/-! ## Guarded groups -/

variable (cfg : ConfigRule N W) (d : TagRefs)

open Classical in
/-- **A guarded role is its role between the projectors of the readers of its group**: on the left the
projectors of its output sort ports at the tags of its output readers, on the right those of its input
sort ports at the tags of its input readers Lemma 17.27. -/
def HRoleP (B B' : Blocks (T := T) Λ dim) (k : CompiledRole N W) : Prop :=
  ∀ (inR : List TagRef) (tt : ℕ) p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
    B' (Fin.castAdd T.letters (ρ.coupon k), cfg.refs k inR tt) p q =
      posOp ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))
          (portProj P (portReaders (W := W) (k.output ρ.words)) (fun j => tt + j)) *
        B (Fin.castAdd T.letters (ρ.coupon k), cfg.refs k inR tt) p q *
          posOp ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))
            (portProj P (portReaders (W := W) k.input) (fun m => tt - nIn k + m))

/-- The positions of the sort ports of a word are distinct. -/
theorem sortPorts_fst_sublist : ∀ (l : List (CompiledLetter N × ℕ)),
    List.Sublist ((l.filterMap fun p => match p.1 with
      | .line _ _ => none
      | a => some (p.2, a)).map Prod.fst) (l.map Prod.snd)
  | [] => List.Sublist.slnil
  | ⟨c, i⟩ :: l => by
    cases c with
    | even => simpa using (sortPorts_fst_sublist l).cons_cons i
    | odd d => simpa using (sortPorts_fst_sublist l).cons_cons i
    | line r d => simpa using (sortPorts_fst_sublist l).cons i

/-- The port readers have distinct positions. -/
theorem portReaders_nodup (w : List (CompiledLetter N)) (pos : ℕ) :
    (((portReaders (W := W) w).map fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W)).map Layer.pos).Nodup := by
  have h1 : ((sortPorts w).map Prod.fst).Nodup := by
    refine (sortPorts_fst_sublist w.zipIdx).nodup ?_
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have h2 : (((portReaders (W := W) w).map fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W)).map Layer.pos) =
      ((sortPorts w).map Prod.fst).map (pos + ·) := by
    simp [portReaders, List.map_map, Function.comp_def]
  rw [h2]
  exact h1.map (add_right_injective pos)

/-- The port readers lie within the word. -/
theorem portReaders_lt (w : List (CompiledLetter N)) : ∀ ℓ ∈ portReaders (W := W) w, ℓ.pos < w.length := by
  intro ℓ hℓ
  unfold portReaders at hℓ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hℓ
  exact sortPorts_lt w p hp

/-- **The projectors a guarded role is read between** (Lemma 17.27): the projectors `P` of the tags, and at the counit,
whose letter carries no centre class, the grade projectors `Pg` of the tags. -/
def roleProj : CompiledRole N W → ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ
  | .counit => Pg
  | _ => P

/-- A property of the projectors of the tags and of the grade projectors holds of the projectors of every role. -/
theorem roleProj_rec {Q : (∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ) → Prop} (hP : Q P)
    (hPg : Q Pg) (k : CompiledRole N W) : Q (roleProj P Pg k) := by
  cases k <;> assumption

/-- When the grade projectors are the projectors of the tags, every role is read between the projectors of the
tags. -/
theorem roleProj_self (k : CompiledRole N W) : roleProj P P k = P := by
  cases k <;> rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
