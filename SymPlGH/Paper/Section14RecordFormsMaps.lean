module

public import SymPlGH.Paper.Section14RecordForms

/-!
# The maps of the system in the form rules: carrying and gathering base vectors

The rules of `Section14RecordForms` read two maps of the system from the kit (proof of Lemma 14.23, `Boxes`, the
two families of maps constructed after Lemma 14.20):

* for a **rotation**, a map `G : U' Q → Q U` carrying the base vectors across the string `Q = Y^∨`; it is made of
  the two transports `π` of the right and of the left base vector, `G = (π_R ⊗ 1)(1 ⊗ π_L)` (`rotG`);
* for a **juxtaposition**, a map `G` from the base vectors of the two product currents to the four base vectors of
  the parts, `G = (1 ⊗ π⁻¹ ⊗ 1)(R* ⊗ R*)` (`juxtG`).

A map `A` **sends** `X` to `Y` (`SendsM`) when `A ∘ X` and `Y` agree at the valid index lists. Sending composes along
compositions and tensor products of maps (`SendsM.comp`, `SendsM.tensor`); the identity sends every value to itself.
`rotG_sends` and `juxtG_sends` derive the laws of the two composite maps from the laws of their parts, each up to a
nonzero constant; `carry_of_sendsM` and `gather_of_sendsM` turn them into the hypotheses of `FormOf.rotate_const`
and `FormOf.juxt_const`. The composites commute with the passages when their parts do (`natural_comp`,
`natural_tensor`, `natural_ident`).

Proof of Lemma 14.23, `Boxes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped BigOperators

/-! ## Values -/

/-- **The identity on a string** (the value of `ENode.ident`). -/
def identVal (W : Word) : NVal := ⟨W, W, fun o i => if o = i then 1 else 0⟩

theorem NVal.tensor_assoc (x y z : NVal) : (x.tensor y).tensor z = x.tensor (y.tensor z) := by
  obtain ⟨xs, xt, xf⟩ := x
  obtain ⟨ys, yt, yf⟩ := y
  obtain ⟨zs, zt, zf⟩ := z
  simp only [NVal.tensor, List.append_assoc, NVal.mk.injEq, true_and]
  funext o i
  simp only [List.length_append, List.take_take, List.drop_take, List.drop_drop,
    Nat.min_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, mul_assoc]

theorem NVal.tensor_smul_left (c : ℂ) (x y : NVal) : (NVal.smul c x).tensor y = NVal.smul c (x.tensor y) := by
  simp only [NVal.tensor, NVal.smul, NVal.mk.injEq, true_and]
  funext o i
  ring

theorem NVal.tensor_smul_right (c : ℂ) (x y : NVal) : x.tensor (NVal.smul c y) = NVal.smul c (x.tensor y) := by
  simp only [NVal.tensor, NVal.smul, NVal.mk.injEq, true_and]
  funext o i
  ring

theorem NVal.smul_smul' (a b : ℂ) (x : NVal) : NVal.smul a (NVal.smul b x) = NVal.smul (a * b) x := by
  simp only [NVal.smul, NVal.mk.injEq, true_and]
  funext o i
  ring

theorem NVal.comp_f {dim : ℕ → ℕ} {A B : NVal} (hAB : A.tgt = B.src) (o m : List ℕ) :
    (NVal.comp dim A B).f o m = sumOver dim A.tgt (fun k => B.f o k * A.f k m) := by
  simp only [NVal.comp]
  exact if_pos hAB

/-! ## Sending -/

/-- **A map sends a value to a value**: `A ∘ X` and `Y` agree at the valid index lists of the target of `A` and of
the source of `X`. -/
def SendsM (dim : ℕ → ℕ) (A X Y : NVal) : Prop :=
  ∀ o i, Valid dim A.tgt o → Valid dim X.src i → sumOver dim A.src (fun m => A.f o m * X.f m i) = Y.f o i

theorem SendsM.ident (dim : ℕ → ℕ) (W : Word) (X : NVal) : SendsM dim (identVal W) X X := by
  intro o i vo _
  exact MagicBlocks.sumOver_delta dim W o vo (fun m => X.f m i)

theorem SendsM.congr {dim : ℕ → ℕ} {A X Y Y' : NVal} (h : SendsM dim A X Y)
    (e : ∀ o i, Valid dim A.tgt o → Valid dim X.src i → Y.f o i = Y'.f o i) : SendsM dim A X Y' :=
  fun o i vo vi => (h o i vo vi).trans (e o i vo vi)

theorem SendsM.smul_left {dim : ℕ → ℕ} {A X Y : NVal} (c : ℂ) (h : SendsM dim A X Y) :
    SendsM dim (NVal.smul c A) X (NVal.smul c Y) := by
  intro o i vo vi
  show sumOver dim A.src (fun m => c * A.f o m * X.f m i) = c * Y.f o i
  rw [← h o i vo vi, ← sumOver_mul_left]
  exact sumOver_congr _ _ fun m _ => by ring

theorem SendsM.smul_right {dim : ℕ → ℕ} {A X Y : NVal} (c : ℂ) (h : SendsM dim A X Y) :
    SendsM dim A (NVal.smul c X) (NVal.smul c Y) := by
  intro o i vo vi
  show sumOver dim A.src (fun m => A.f o m * (c * X.f m i)) = c * Y.f o i
  rw [← h o i vo vi, ← sumOver_mul_left]
  exact sumOver_congr _ _ fun m _ => by ring

/-- **Sending composes**: if `A` sends `X` to `Y` and `B` sends `Y` to `Z`, then `B ∘ A` sends `X` to `Z`. -/
theorem SendsM.comp {dim : ℕ → ℕ} {A B X Y Z : NVal} (hAB : A.tgt = B.src) (hYX : Y.src = X.src)
    (h₁ : SendsM dim A X Y) (h₂ : SendsM dim B Y Z) : SendsM dim (NVal.comp dim A B) X Z := by
  intro o i vo vi
  show sumOver dim A.src (fun m => (NVal.comp dim A B).f o m * X.f m i) = Z.f o i
  simp only [NVal.comp_f hAB]
  calc sumOver dim A.src (fun m => sumOver dim A.tgt (fun k => B.f o k * A.f k m) * X.f m i)
      = sumOver dim A.tgt (fun k => B.f o k * sumOver dim A.src (fun m => A.f k m * X.f m i)) := by
        simp only [← sumOver_mul_right, ← sumOver_mul_left]
        rw [sumOver_comm]
        exact sumOver_congr _ _ fun k _ => sumOver_congr _ _ fun m _ => by ring
    _ = sumOver dim A.tgt (fun k => B.f o k * Y.f k i) :=
        sumOver_congr _ _ fun k vk => by rw [h₁ k i vk vi]
    _ = Z.f o i := by
        rw [hAB]
        exact h₂ o i vo (by rw [hYX]; exact vi)

/-- **Sending is compatible with tensor products**: `A ⊗ B` sends `X ⊗ X'` to `Y ⊗ Y'`. -/
theorem SendsM.tensor {dim : ℕ → ℕ} {A B X X' Y Y' : NVal} (hX : X.tgt.length = A.src.length)
    (hY : Y.tgt.length = A.tgt.length) (hXY : Y.src.length = X.src.length)
    (h₁ : SendsM dim A X Y) (h₂ : SendsM dim B X' Y') :
    SendsM dim (A.tensor B) (X.tensor X') (Y.tensor Y') := by
  intro o i vo vi
  have vo₁ : Valid dim A.tgt (o.take A.tgt.length) := vo.take_append
  have vo₂ : Valid dim B.tgt (o.drop A.tgt.length) := vo.drop_append
  have vi₁ : Valid dim X.src (i.take X.src.length) := vi.take_append
  have vi₂ : Valid dim X'.src (i.drop X.src.length) := vi.drop_append
  show sumOver dim (A.src ++ B.src) (fun m => A.f (o.take A.tgt.length) (m.take A.src.length) *
      B.f (o.drop A.tgt.length) (m.drop A.src.length) *
        (X.f (m.take X.tgt.length) (i.take X.src.length) * X'.f (m.drop X.tgt.length) (i.drop X.src.length))) =
    Y.f (o.take Y.tgt.length) (i.take Y.src.length) * Y'.f (o.drop Y.tgt.length) (i.drop Y.src.length)
  rw [hX, hY, hXY, ← h₁ _ _ vo₁ vi₁, ← h₂ _ _ vo₂ vi₂, sumOver_append_words, ← sumOver_mul_right]
  refine sumOver_congr _ _ fun m₁ vm₁ => ?_
  rw [← sumOver_mul_left]
  refine sumOver_congr _ _ fun m₂ _ => ?_
  have l₁ : m₁.length = A.src.length := valid_length vm₁
  simp only [List.take_left' l₁, List.drop_left' l₁]
  ring

/-! ## Naturality of composites -/

section Natural

variable {Kt : OpenKit}

/-- A value commutes with the passages of both colours. -/
def NaturalVal (Kt : OpenKit) (A : NVal) : Prop := ∀ s : Bool, IsNaturalMap Kt.dim Kt.q (Kt.pass s) A.src A.tgt A.f

theorem natural_ident (W : Word) : NaturalVal Kt (identVal W) := fun s =>
  isNaturalMap_identity (dim := Kt.dim) (n := Kt.q) (h := Kt.pass s) W

theorem natural_tensor {A B : NVal} (hA : NaturalVal Kt A) (hB : NaturalVal Kt B) : NaturalVal Kt (A.tensor B) :=
  fun s => isNaturalMap_tensor (hA s) (hB s)

theorem natural_comp {A B : NVal} (hAB : A.tgt = B.src) (hA : NaturalVal Kt A) (hB : NaturalVal Kt B) :
    NaturalVal Kt (NVal.comp Kt.dim A B) := by
  intro s
  have c := isNaturalMap_comp (hA s) (hAB ▸ hB s)
  refine c.congr_valid fun o i _ _ => ?_
  rw [NVal.comp_f hAB]

theorem natural_smul {A : NVal} (c : ℂ) (hA : NaturalVal Kt A) : NaturalVal Kt (NVal.smul c A) :=
  fun s => SymPlGH.Paper.WireSystemRoute.isNaturalMap_const_mul c (hA s)

end Natural

/-! ## The map of a rotation: two transports -/

/-- **The map carrying the base vectors of a rotation across a string**: the transport `π_L` of the left base vector
on `AL' Q → Q AL`, beside the identity on the right wire `AR'`, followed by the transport `π_R` on `AR' Q → Q AR`
beside the identity on `AL`: from `AR' AL' Q` to `Q AR AL`. -/
def rotG (dim : ℕ → ℕ) (TR TL : NVal) (AR' AL : Word) : NVal :=
  NVal.comp dim ((identVal AR').tensor TL) (TR.tensor (identVal AL))

/-- **The carrying law of the map of a rotation**: if `π_R` carries `β_R'` across `Q` to `c_R β_R` and `π_L` carries
`β_L'` to `c_L β_L`, then `rotG` carries `β_R' ⊗ β_L'` across `Q` to `c_R c_L (β_R ⊗ β_L)`. -/
theorem rotG_sends {dim : ℕ → ℕ} {TR TL bR' bL' bR bL : NVal} {Q AR' AL' AR AL : Word} {cR cL : ℂ}
    (hTRs : TR.src = AR' ++ Q) (hTRt : TR.tgt = Q ++ AR) (hTLs : TL.src = AL' ++ Q) (hTLt : TL.tgt = Q ++ AL)
    (hbR' : bR'.tgt = AR') (hbR's : bR'.src = []) (hbL's : bL'.src = []) (hbR : bR.tgt = AR) (hbRs : bR.src = [])
    (hbL : bL.tgt = AL) (hbLs : bL.src = [])
    (hR : SendsM dim TR (bR'.tensor (identVal Q)) (NVal.smul cR ((identVal Q).tensor bR)))
    (hL : SendsM dim TL (bL'.tensor (identVal Q)) (NVal.smul cL ((identVal Q).tensor bL))) :
    SendsM dim (rotG dim TR TL AR' AL) ((bR'.tensor bL').tensor (identVal Q))
      (NVal.smul (cR * cL) ((identVal Q).tensor (bR.tensor bL))) := by
  have s₁ := (SendsM.ident dim AR' bR').tensor (by rw [hbR']; rfl) (by rw [hbR']; rfl) rfl hL
  have s₂ := (hR.tensor (X := bR'.tensor (identVal Q)) (by simp [NVal.tensor, identVal, hbR', hTRs])
    (by simp [NVal.tensor, NVal.smul, identVal, hTRt, hbR]) (by simp [NVal.tensor, NVal.smul, identVal, hbR's, hbRs])
    (SendsM.ident dim AL bL)).smul_right cL
  rw [NVal.tensor_assoc]
  have e₁ : bR'.tensor (NVal.smul cL ((identVal Q).tensor bL)) =
      NVal.smul cL ((bR'.tensor (identVal Q)).tensor bL) := by
    rw [NVal.tensor_smul_right, NVal.tensor_assoc]
  have e₂ : NVal.smul cL ((NVal.smul cR ((identVal Q).tensor bR)).tensor bL) =
      NVal.smul (cR * cL) ((identVal Q).tensor (bR.tensor bL)) := by
    rw [NVal.tensor_smul_left, NVal.smul_smul', NVal.tensor_assoc, mul_comm]
  rw [e₁] at s₁
  rw [e₂] at s₂
  refine SendsM.comp ?_ ?_ s₁ s₂
  · show AR' ++ TL.tgt = TR.src ++ AL
    rw [hTLt, hTRs, List.append_assoc]
  · simp [NVal.tensor, NVal.smul, identVal, hbR's, hbL's, hbLs]

/-- **The carrying law in the form of the rotation rule** (`FormOf.rotate_const`): a map `G : U' Q → Q U` sending
`β' ⊗ 1_Q` to `c (1_Q ⊗ β)` carries `β'` across `Q` to `c β`. -/
theorem carry_of_sendsM {dim : ℕ → ℕ} {G b' b : NVal} {Q U' UB : Word} {c : ℂ} (hG : G.src = U' ++ Q)
    (hGt : G.tgt = Q ++ UB) (hb's : b'.src = []) (hb't : b'.tgt = U') (hbs : b.src = [])
    (h : SendsM dim G (b'.tensor (identVal Q)) (NVal.smul c ((identVal Q).tensor b))) :
    ∀ z x u, Valid dim Q z → Valid dim Q x → Valid dim G.tgt (z ++ u) →
      sumOver dim b'.tgt (fun u' => G.f (z ++ u) (u' ++ x) * b'.f u' []) =
        c * ((if z = x then 1 else 0) * b.f u []) := by
  intro z x u vz vx vzu
  have hx : Valid dim (b'.tensor (identVal Q)).src x := by
    show Valid dim (b'.src ++ Q) x
    rw [hb's]; exact vx
  have e := h (z ++ u) x vzu hx
  have lz : z.length = Q.length := valid_length vz
  have lx : x.length = Q.length := valid_length vx
  simp only [NVal.tensor, NVal.smul, identVal, hb's, hbs, List.length_nil, List.take_zero, List.drop_zero,
    List.take_left' lz, List.drop_left' lz] at e
  rw [List.take_of_length_le (le_of_eq lx), List.drop_of_length_le (le_of_eq lx)] at e
  rw [← e, hG, sumOver_append_words, hb't]
  refine sumOver_congr _ _ fun u' vu' => ?_
  have lu' : u'.length = U'.length := valid_length vu'
  symm
  rw [sumOver_congr _ _ (fun q _ => show G.f (z ++ u) (u' ++ q) * (b'.f ((u' ++ q).take U'.length) [] *
      (if (u' ++ q).drop U'.length = x then (1 : ℂ) else 0)) =
      G.f (z ++ u) (u' ++ q) * b'.f u' [] * (if q = x then 1 else 0) by
        rw [List.take_left' lu', List.drop_left' lu', mul_assoc]), sumOver_delta_right dim Q x vx]

/-! ## The map of a juxtaposition: two splittings and one transport -/

/-- **The map gathering the base vectors of a juxtaposition**: the splittings `R*` of the product currents of the two
sides (`SR : UR → W₁' W''`, `SL : UL → W₁ W₂`), followed by the inverse transport `π⁻¹ : W'' W₁ → W₁ W₂'` beside
the identities on `W₁'` and `W₂`: from `UR UL` to `W₁' W₁ W₂' W₂`. -/
def juxtG (dim : ℕ → ℕ) (SR SL Pinv : NVal) (W₁' W₂ : Word) : NVal :=
  NVal.comp dim (SR.tensor SL) ((identVal W₁').tensor (Pinv.tensor (identVal W₂)))

/-- **The gathering law of the map of a juxtaposition**: if `R*` sends `β_R` to `c_R (β₁' ⊗ β'')` and `β_L` to
`c_L (β₁ ⊗ β₂)`, and `π⁻¹` sends `β'' ⊗ β₁` to `c_P (β₁ ⊗ β₂')`, then `juxtG` sends `β_R ⊗ β_L` to
`c_R c_L c_P ((β₁' ⊗ β₁) ⊗ (β₂' ⊗ β₂))`. -/
theorem juxtG_sends {dim : ℕ → ℕ} {SR SL Pinv bR bL b₁' b'' b₁ b₂ b₂' : NVal} {W₁' W'' W₁ W₂ : Word}
    {cR cL cP : ℂ}
    (hSRt : SR.tgt = W₁' ++ W'') (hSLt : SL.tgt = W₁ ++ W₂) (hPs : Pinv.src = W'' ++ W₁)
    (hbR : bR.tgt = SR.src) (hbRs : bR.src = []) (hbLs : bL.src = []) (hb₁' : b₁'.tgt = W₁') (hb'' : b''.tgt = W'')
    (hb₁ : b₁.tgt = W₁) (hb₂ : b₂.tgt = W₂) (hb₂'t : b₂'.tgt.length = (Pinv.tgt.drop W₁.length).length)
    (hPt : Pinv.tgt = W₁ ++ Pinv.tgt.drop W₁.length)
    (hs₁' : b₁'.src = []) (hs'' : b''.src = []) (hs₁ : b₁.src = []) (hs₂ : b₂.src = []) (hs₂' : b₂'.src = [])
    (hR : SendsM dim SR bR (NVal.smul cR (b₁'.tensor b'')))
    (hL : SendsM dim SL bL (NVal.smul cL (b₁.tensor b₂)))
    (hP : SendsM dim Pinv (b''.tensor b₁) (NVal.smul cP (b₁.tensor b₂'))) :
    SendsM dim (juxtG dim SR SL Pinv W₁' W₂) (bR.tensor bL)
      (NVal.smul (cR * cL * cP) ((b₁'.tensor b₁).tensor (b₂'.tensor b₂))) := by
  have s₁ := hR.tensor (B := SL) (X' := bL) (Y' := NVal.smul cL (b₁.tensor b₂)) (by rw [hbR])
    (by simp [NVal.smul, NVal.tensor, hb₁', hb'', hSRt]) (by simp [NVal.smul, NVal.tensor, hbRs, hs₁', hs'']) hL
  have e₁ : (NVal.smul cR (b₁'.tensor b'')).tensor (NVal.smul cL (b₁.tensor b₂)) =
      NVal.smul (cR * cL) (b₁'.tensor ((b''.tensor b₁).tensor b₂)) := by
    rw [NVal.tensor_smul_left, NVal.tensor_smul_right, NVal.smul_smul', NVal.tensor_assoc,
      ← NVal.tensor_assoc b'' b₁ b₂]
  rw [e₁] at s₁
  have s₂ := ((SendsM.ident dim W₁' b₁').tensor (by rw [hb₁']; rfl) (by rw [hb₁']; rfl) rfl
    (hP.tensor (B := identVal W₂) (X' := b₂) (Y' := b₂) (by simp [NVal.tensor, hb'', hb₁, hPs])
      (by
        show (b₁.tensor b₂').tgt.length = Pinv.tgt.length
        rw [hPt]
        simp [NVal.tensor, hb₁, hb₂'t])
      (by simp [NVal.smul, NVal.tensor, hs'', hs₁, hs₂'])
      (SendsM.ident dim W₂ b₂))).smul_right (cR * cL)
  have e₂ : b₁'.tensor ((NVal.smul cP (b₁.tensor b₂')).tensor b₂) =
      NVal.smul cP ((b₁'.tensor b₁).tensor (b₂'.tensor b₂)) := by
    rw [NVal.tensor_smul_left, NVal.tensor_smul_right, NVal.tensor_assoc b₁ b₂' b₂, NVal.tensor_assoc]
  rw [e₂, NVal.smul_smul'] at s₂
  refine SendsM.comp ?_ ?_ s₁ s₂
  · show SR.tgt ++ SL.tgt = W₁' ++ (Pinv.src ++ W₂)
    rw [hSRt, hSLt, hPs]
    simp
  · simp [NVal.smul, NVal.tensor, hbRs, hbLs, hs₁', hs'', hs₁, hs₂]

/-- **The gathering law in the form of the juxtaposition rule** (`FormOf.juxt_const`). -/
theorem gather_of_sendsM {dim : ℕ → ℕ} {G base b₁ b₂ : NVal} {n₁ : ℕ} {c : ℂ} (hbs : base.src = [])
    (hb₁ : b₁.tgt.length = n₁) (h : SendsM dim G base (NVal.smul c (b₁.tensor b₂))) :
    ∀ m, Valid dim G.tgt m → sumOver dim G.src (fun u => G.f m u * base.f u []) =
      c * (b₁.f (m.take n₁) [] * b₂.f (m.drop n₁) []) := by
  intro m vm
  have e := h m [] vm (by rw [hbs]; exact List.Forall₂.nil)
  rw [e]
  simp [NVal.smul, NVal.tensor, hb₁]

/-! ## The snake as a composite of values -/

theorem sumOver_delta_left' {dim : ℕ → ℕ} (W : Word) (y' : List ℕ) (vy : Valid dim W y') (f : List ℕ → ℂ) :
    sumOver dim W (fun m => (if m = y' then 1 else 0) * f m) = f y' := by
  rw [← sumOver_delta_right dim W y' vy f]
  exact sumOver_congr _ _ fun m _ => mul_comm _ _

/-- **The snake of a rotation written with identities and the cup** (the nodes of `formSound_rotate`): the string `P`
bent from the output of `J` to the input by the pairing (`(1_Q ⊗ J)` closed), composed with `G`, and then the cup of
`Q` placed between the input `U'` and the identity on `P`. -/
def snakeComposite (dim : ℕ → ℕ) (U' Q P : Word) (G J : NVal) : NVal :=
  NVal.comp dim (NVal.insertOut U'.length (NVal.cupOf Q) (identVal U'))
    ((NVal.comp dim G (NVal.closeOut dim 0 Q.length ((identVal Q).tensor J))).tensor (identVal P))

theorem closeIdent_f {dim : ℕ → ℕ} {Q : Word} {J : NVal} (o k : List ℕ) (vk : Valid dim (Q ++ J.src) k) :
    (NVal.closeOut dim 0 Q.length ((identVal Q).tensor J)).f o k =
      J.f ((k.take Q.length).reverse ++ o) (k.drop Q.length) := by
  have vz : Valid dim Q (k.take Q.length) := vk.take_append
  show sumOver dim (((Q ++ J.tgt).drop 0).take Q.length) (fun u =>
      (if (o.take 0 ++ u ++ u.reverse ++ o.drop 0).take Q.length = k.take Q.length then (1 : ℂ) else 0) *
        J.f ((o.take 0 ++ u ++ u.reverse ++ o.drop 0).drop Q.length) (k.drop Q.length)) = _
  simp only [List.drop_zero, List.take_zero, List.nil_append, List.take_left]
  rw [← sumOver_delta_left' Q _ vz (fun u => J.f (u.reverse ++ o) (k.drop Q.length))]
  refine sumOver_congr _ _ fun u vu => ?_
  have lu : u.length = Q.length := valid_length vu
  rw [List.append_assoc, List.take_left' lu, List.drop_left' lu]

theorem snakeComposite_src (dim : ℕ → ℕ) (U' Q P : Word) (G J : NVal) :
    (snakeComposite dim U' Q P G J).src = U' := rfl

theorem snakeComposite_tgt {dim : ℕ → ℕ} {U' Q P R : Word} {G J : NVal} (hQP : WordNode.dualWord Q = P)
    (hJ : J.tgt = P ++ R) : (snakeComposite dim U' Q P G J).tgt = R ++ WordNode.dualWord Q := by
  show ((Q ++ J.tgt).take 0 ++ (Q ++ J.tgt).drop (0 + 2 * Q.length)) ++ P = _
  rw [hJ, hQP, List.take_zero, List.nil_append,
    show Q ++ (P ++ R) = (Q ++ P) ++ R by simp,
    List.drop_left' (by rw [← hQP]; simp [length_dualWord']; omega)]

/-- **The composite of the snake agrees with the snake** at the valid index lists. -/
theorem snakeComposite_f {dim : ℕ → ℕ} {U' Q P R : Word} {G J : NVal} (hQP : WordNode.dualWord Q = P)
    (hG : G.src = U' ++ Q) (hGt : G.tgt = Q ++ J.src) (hJ : J.tgt = P ++ R) (o b' : List ℕ)
    (vo : Valid dim (R ++ P) o) (vb : Valid dim U' b') :
    (snakeComposite dim U' Q P G J).f o b' = (snakeVal dim U' Q R G J).f o b' := by
  have lQP : P.length = Q.length := by rw [← hQP, length_dualWord']
  have hJqt : (NVal.closeOut dim 0 Q.length ((identVal Q).tensor J)).tgt = R := by
    show (Q ++ J.tgt).take 0 ++ (Q ++ J.tgt).drop (0 + 2 * Q.length) = R
    rw [hJ, List.take_zero, List.nil_append,
      show Q ++ (P ++ R) = (Q ++ P) ++ R by simp, List.drop_left' (by simp; omega)]
  have hXf : ∀ o i, (NVal.comp dim G (NVal.closeOut dim 0 Q.length ((identVal Q).tensor J))).f o i =
      sumOver dim G.tgt (fun k => (NVal.closeOut dim 0 Q.length ((identVal Q).tensor J)).f o k * G.f k i) :=
    fun o i => NVal.comp_f (by rw [hGt]; rfl) o i
  have hCt : (NVal.insertOut U'.length (NVal.cupOf Q) (identVal U')).tgt = U' ++ (Q ++ P) := by
    show U'.take U'.length ++ (Q ++ WordNode.dualWord Q) ++ U'.drop U'.length = _
    simp [hQP]
  have hTs : ((NVal.comp dim G (NVal.closeOut dim 0 Q.length ((identVal Q).tensor J))).tensor
      (identVal P)).src = U' ++ (Q ++ P) := by
    show G.src ++ P = _
    rw [hG]; simp
  have vP : Valid dim P (o.drop R.length) := vo.drop_append
  have vx : Valid dim Q (o.drop R.length).reverse := by
    have := valid_dualWord_reverse (W := P) vP
    rwa [← hQP, dualWord_dualWord] at this
  have lo : (o.drop R.length).length = Q.length := by rw [valid_length vP, lQP]
  unfold snakeComposite
  rw [NVal.comp_f (by rw [hCt, hTs]), hCt, sumOver_append_words]
  refine (sumOver_congr _ _ fun u vu => ?_).trans ((sumOver_delta_right dim U' b' vb (fun u =>
    (NVal.comp dim G (NVal.closeOut dim 0 Q.length ((identVal Q).tensor J))).f (o.take R.length)
      (u ++ (o.drop R.length).reverse))).trans ?_)
  · have lu : u.length = U'.length := valid_length vu
    rw [sumOver_append_words]
    rw [← sumOver_delta_left' Q _ vx (fun q =>
      (NVal.comp dim G (NVal.closeOut dim 0 Q.length ((identVal Q).tensor J))).f (o.take R.length) (u ++ q) *
        (if u = b' then 1 else 0))]
    refine sumOver_congr _ _ fun q vq => ?_
    have lq : q.length = Q.length := valid_length vq
    rw [← MagicBlocks.sumOver_delta dim P (o.drop R.length) vP (fun p =>
      (if q = (o.drop R.length).reverse then (1 : ℂ) else 0) *
        ((NVal.comp dim G (NVal.closeOut dim 0 Q.length ((identVal Q).tensor J))).f (o.take R.length) (u ++ q) *
          (if u = b' then 1 else 0)))]
    refine sumOver_congr _ _ fun p vp => ?_
    have lp : p.length = Q.length := by rw [valid_length vp, lQP]
    set X := NVal.comp dim G (NVal.closeOut dim 0 Q.length ((identVal Q).tensor J)) with hX
    have hXt' : X.tgt.length = R.length := by rw [show X.tgt = _ from hJqt]
    have hXs' : X.src.length = U'.length + Q.length := by
      show G.src.length = _
      rw [hG, List.length_append]
    simp only [NVal.tensor, NVal.insertOut, NVal.cupOf, identVal, hXt', hXs', List.length_append,
      length_dualWord']
    have e1 : (u ++ (q ++ p)).take (U'.length + Q.length) = u ++ q := by
      rw [← List.append_assoc, List.take_left' (by simp [lu, lq])]
    have e2 : (u ++ (q ++ p)).drop (U'.length + Q.length) = p := by
      rw [← List.append_assoc, List.drop_left' (by simp [lu, lq])]
    have e3 : (u ++ (q ++ p)).drop U'.length = q ++ p := List.drop_left' lu
    have e4 : (u ++ (q ++ p)).take U'.length = u := List.take_left' lu
    have e5 : (u ++ (q ++ p)).drop (U'.length + (Q.length + Q.length)) = [] := by
      rw [List.drop_eq_nil_iff]; simp [lu, lq, lp, lQP]
    rw [e1, e2, e3, e4, e5, List.append_nil, List.take_of_length_le (l := q ++ p) (i := Q.length + Q.length) (by simp [lq, lp]),
      List.drop_left' lq, List.take_left' lq]
    simp only [true_and]
    by_cases hp : o.drop R.length = p
    · subst hp
      by_cases hq : q = (o.drop R.length).reverse
      · subst hq; simp
      · have : ¬ o.drop R.length = q.reverse := fun e => hq (by rw [e, List.reverse_reverse])
        simp [hq, this]
    · simp [hp]
  · rw [hXf]
    simp only [snakeVal]
    rw [hGt, sumOver_append_words]
    refine sumOver_congr _ _ fun z vz => sumOver_congr _ _ fun w vw => ?_
    have lz : z.length = Q.length := valid_length vz
    rw [closeIdent_f _ _ (List.rel_append vz vw), List.take_left' lz, List.drop_left' lz]
    ring

end SymPlGH.Paper.Section14Record
