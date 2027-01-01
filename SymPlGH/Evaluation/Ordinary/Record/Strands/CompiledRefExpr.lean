module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayers
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RefExpressions
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateAtoms
public import SymPlGH.Evaluation.Ordinary.Record.WitnessFit

/-!
# The compiled expression as a plane expression with references

See Lemma 17.27 and Theorem 17.23.

A plane expression over a signature, with its readers, becomes a plane expression with references
over the signature with readers (`withReaders`: the coupons followed by one reader per letter):
every coupon takes the references of its configuration from a list read in the order of the
coupons, and the `t`-th reader reads the `t`-th tag (`decorate`). For the compiled expression the
references of the roles are those of the rule of configurations along the layers (`layerRefsS`),
and its template is the template of the compiled layers at their slots
(`template_compiledRefExpr`): the compiled template is the template of one closed plane expression
with references.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

variable {n : ℕ}

/-! ## The signature with readers -/

/-- **The signature with readers**: the coupons of `S` followed by one reader per letter. -/
@[reducible] def withReaders (S : CouponSignature n) : CouponSignature n where
  coupons := S.coupons + n
  input := Fin.addCases S.input (fun a => [a])
  output := Fin.addCases S.output (fun a => [a])

/-- The input of a coupon in the signature with readers. -/
theorem withReaders_input_coupon (S : CouponSignature n) (k : Fin S.coupons) :
    (withReaders S).input (Fin.castAdd n k) = S.input k :=
  by show Fin.addCases (motive := fun _ => List (Fin n)) S.input (fun a => [a]) (Fin.castAdd n k) = _; exact Fin.addCases_left k

/-- The output of a coupon in the signature with readers. -/
theorem withReaders_output_coupon (S : CouponSignature n) (k : Fin S.coupons) :
    (withReaders S).output (Fin.castAdd n k) = S.output k :=
  by show Fin.addCases (motive := fun _ => List (Fin n)) S.output (fun a => [a]) (Fin.castAdd n k) = _; exact Fin.addCases_left k

/-- The input of a reader is its letter. -/
theorem withReaders_input_reader (S : CouponSignature n) (a : Fin n) :
    (withReaders S).input (Fin.natAdd S.coupons a) = [a] :=
  by show Fin.addCases (motive := fun _ => List (Fin n)) S.input (fun a => [a]) (Fin.natAdd S.coupons a) = _; exact Fin.addCases_right a

/-- The output of a reader is its letter. -/
theorem withReaders_output_reader (S : CouponSignature n) (a : Fin n) :
    (withReaders S).output (Fin.natAdd S.coupons a) = [a] :=
  by show Fin.addCases (motive := fun _ => List (Fin n)) S.output (fun a => [a]) (Fin.natAdd S.coupons a) = _; exact Fin.addCases_right a

/-- The programs of the coupons and of the readers of the signature with readers. -/
def couponsWithReaders {S : CouponSignature n} {α : Type} (couponL : Fin S.coupons → α) (readerL : Fin n → α) :
    Fin (withReaders S).coupons → α :=
  Fin.addCases couponL readerL

/-! ## Transport along equalities of words -/

/-- Transport of a plane expression along equalities of its words. -/
def castP {A : Type} {inp out : A → List (Fin n)} {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (e : PExpr A inp out u v) : PExpr A inp out u' v' :=
  hu ▸ hv ▸ e

section Cast

variable {S : CouponSignature n} {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')

/-- Casting does not change the atoms. -/
theorem atoms_castP {A : Type} {inp out : A → List (Fin n)} (e : PExpr A inp out u v) :
    PExpr.atoms (castP hu hv e) = PExpr.atoms e := by
  subst hu; subst hv; rfl

/-- Casting does not change the value. -/
theorem value_castP {A : Type} {inp out : A → List (Fin n)} (dim : Fin n → ℕ) {K : Type} [CommRing K]
    (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) (e : PExpr A inp out u v) :
    PExpr.value dim M (castP hu hv e) =
      (PExpr.value dim M e).submatrix (Equiv.cast (congrArg (WordIdx dim) hv.symm))
        (Equiv.cast (congrArg (WordIdx dim) hu.symm)) := by
  subst hu; subst hv; rfl

end Cast

/-! ## Decorating an expression with references -/

/-- The number of coupons of an expression. -/
def couponCount {S : CouponSignature n} : ∀ {u v : List (Fin n)}, Expr S u v → ℕ
  | _, _, .coupon _ => 1
  | _, _, .id _ => 0
  | _, _, .read _ => 0
  | _, _, .comp f g => couponCount f + couponCount g
  | _, _, .tensor f g => couponCount f + couponCount g

variable {S : CouponSignature n} (f : ℕ → TagRefs)

/-- **An expression with references**: the coupon number `i` takes the references `f i`, the reader
number `t` reads the `t`-th tag; the counters start at `i` and `t`. -/
def decorate : ∀ {u v : List (Fin n)}, Expr S u v → ℕ → ℕ → RefExpr (withReaders S) u v
  | _, _, .coupon k, i, _ =>
      castP (withReaders_input_coupon S k) (withReaders_output_coupon S k) (.atom (Fin.castAdd n k, f i))
  | _, _, .id w, _, _ => .id w
  | _, _, .read a, _, t =>
      castP (withReaders_input_reader S a) (withReaders_output_reader S a)
        (.atom (Fin.natAdd S.coupons a, Ribbon.readerRefs t))
  | _, _, .comp e₁ e₂, i, t => .comp (decorate e₁ i t) (decorate e₂ (i + couponCount e₁) (t + tagCount e₁))
  | _, _, .tensor e₁ e₂, i, t => .tensor (decorate e₁ i t) (decorate e₂ (i + couponCount e₁) (t + tagCount e₁))

/-- Transport of the words commutes with decorating. -/
theorem decorate_castExpr {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
    {u u' v v' : List (Fin T.letters)} (hu : u = u') (hv : v = v') (e : Expr T.signature u v) (i t : ℕ) :
    decorate f (castExpr hu hv e) i t = castP hu hv (decorate f e i t) := by
  subst hu; subst hv; rfl

/-- Casting does not change the coupon count. -/
theorem couponCount_castExpr {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
    {u u' v v' : List (Fin T.letters)} (hu : u = u') (hv : v = v') (e : Expr T.signature u v) :
    couponCount (castExpr hu hv e) = couponCount e := by
  subst hu; subst hv; rfl

variable {m R : ℕ} (s : Fin n → ℕ) (couponL : Fin S.coupons → List (LocalEntry m R))
  (readerL : Fin n → List (LocalEntry m R))

/-! ## The compiled expression -/

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- **The references of the roles along the layers**, by the rule of configurations. -/
def layerRefsS : List (Layer N W) → List (CompiledLetter N) → List TagRef → ℕ → List TagRefs
  | [], _, _, _ => []
  | ⟨pos, .read _⟩ :: rest, w, rs, t => layerRefsS rest w (rs.set pos (false, t)) (t + 1)
  | ⟨pos, .role k⟩ :: rest, w, rs, t =>
      cfg.refs k (inRefs pos k.input.length rs) t ::
        layerRefsS rest (Layer.apply ρ.words ⟨pos, .role k⟩ w)
          (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) t ++ rs.drop (pos + k.input.length)) t

/-- The references of the coupons of the compiled expression: the root, then the roles. -/
def compiledRefs (groups : List (Group N W)) (i : ℕ) : TagRefs :=
  (cfg.root :: layerRefsS ρ cfg (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)] 0).getD i cfg.root

/-- **The compiled expression with references.** -/
def compiledRefExpr (groups : List (Group N W)) : RefExpr (withReaders T.signature) [] [] :=
  decorate (compiledRefs ρ cfg groups) (compiledExpr ρ groups) 0 0

variable {m R : ℕ} (s : Fin T.letters → ℕ) (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-- The coupon count of an operation expression is one for a role and zero for a read. -/
theorem couponCount_opExpr (op : LayerOp N W) :
    couponCount (opExpr ρ op) = match op with | .read _ => 0 | .role _ => 1 := by
  cases op with
  | read a => rfl
  | role k => exact couponCount_castExpr _ _ _

/-- The coupon count of a layer expression is one for a role and zero for a read. -/
theorem couponCount_layerExpr (l r : List (CompiledLetter N)) (op : LayerOp N W) :
    couponCount (layerExpr ρ l r op) = match op with | .read _ => 0 | .role _ => 1 := by
  simp only [layerExpr, couponCount_castExpr, couponCount, couponCount_opExpr]
  cases op <;> rfl

/-- The tag count of a layer expression is one for a read and zero for a role. -/
theorem tagCount_layerExpr_match (l r : List (CompiledLetter N)) (op : LayerOp N W) :
    tagCount (layerExpr ρ l r op) = match op with | .read _ => 1 | .role _ => 0 := by
  rw [tagCount_layerExpr, tagCount_opExpr]
  cases op <;> rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
