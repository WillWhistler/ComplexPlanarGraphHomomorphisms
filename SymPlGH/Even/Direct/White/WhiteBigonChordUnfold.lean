module

public import SymPlGH.Even.Direct.White.WhiteBigonChordInterior
public import SymPlGH.Even.Direct.HostPassageStrip
public import SymPlGH.Even.Direct.StemBundle

/-!
# The host passage of the white bigon unfolds into strips

Theorem 14.10: splitting the segment at each product puts one visit on each leaf
in reverse factor order along the wire, since `Γ_W(D₁D₂) = Γ_W(D₁)Γ_W(D₂)` acts on `W` with the right factor first. At
a corner this is a stem strip and at a fringe it is the visit of Lemma 14.7, which gives a presentation with no
persistent host passages. The host passage written by the splice is unfolded over its segment: every corner of the
segment, the corner of a live dart or of a fringe leaf, gets one strip of the word on its stem next to the corner, and
the strip writes its outer `Y` ribbon into a grouping junction (a strip on a stem has its old wire between
grouping junctions; Lemma 14.23) which passes the word on to the strip of the next corner.

* `ReplayTable.strip_corner_hostBlock`: a strip on the stem of a corner, summed over the leg between them, is the host
  passage of the corner matrix (Lemma 14.13, the matrix form of `strip_hostPass_region`).
* `junction_after_strip`, `junction_region`: a grouping junction of one crossing after a strip is the identity.
* `ReplayTable.unfold_step`, `ReplayTable.unfold_stepJ`: the first corner of the segment of a host passage leaves the
  segment as the strip of the word on its stem (`hostProduct`), the passage running on over the rest of the segment.
* `ReplayTable.unfold_segment`: **a host passage over a segment of corners is the segment with one strip and one
  junction at every corner.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Junction

variable {K : Type} [CommRing K] (A : Alphabet K)

/-- **A grouping junction of one crossing after a strip is the identity** (Lemma 14.23): summed over the ribbon between
them, the strip followed by the junction is the strip writing the far ribbon of the junction. -/
theorem junction_after_strip (ws : WordProgram) (word : ℕ → Word) (label legIn yIn yo y legOut e₀ aW : ℕ)
    (W : Word) (empty : ws.word e₀ = []) (hW : ws.word aW = W) (wyo : word yo = W) (wy : word y = W)
    (ne : yo ≠ legIn ∧ yo ≠ yIn ∧ yo ≠ legOut ∧ yo ≠ y) (c : ℕ → List ℕ) (vy : Valid A.dim W (c y)) :
    regionValue A ws word [yo] [stripNode label legIn yIn yo legOut,bundleNode e₀ aW yo [(y,false)]] c =
      regionValue A ws word [] [stripNode label legIn yIn y legOut] c := by
  obtain ⟨n1,n2,n3,n4⟩ := ne
  unfold regionValue
  simp only [sumCol,wyo,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have J : ∀ l, Valid A.dim W l → vertexTensor A ws word (Function.update c yo l) (bundleNode e₀ aW yo [(y,false)]) =
      if l = c y then 1 else 0 := by
    intro l vl
    rw [vertexTensor_bundle A ws word e₀ aW yo [(y,false)] _ empty
      (by rw [Function.update_self,hW]; exact valid_length vl)]
    simp [crossColour,portColour,Function.update_self,Function.update_of_ne (Ne.symm n4)]
  rw [sumOver_congr A.dim W (g := fun l => vertexTensor A ws word (Function.update c yo l)
      (stripNode label legIn yIn yo legOut) * (if l = c y then 1 else 0)) fun l vl => by rw [J l vl],
    sumOver_delta_right A.dim W (c y) vy]
  have ren : renameNode (fun e => if e = yo then y else e) (stripNode label legIn yIn yo legOut) =
      stripNode label legIn yIn y legOut := by
    simp [renameNode,stripNode,Ne.symm n1,Ne.symm n2,Ne.symm n3]
  rw [← ren]
  refine (vertexTensor_rename_ports A ws word word (Function.update c yo (c y)) c _ _ (fun p hp => ?_)
    (fun p hp => ?_)).symm
  · by_cases e : p.1 = yo
    · rw [ite_eq_left e,e,wy,wyo]
    · rw [ite_eq_right e]
  · by_cases e : p.1 = yo
    · rw [ite_eq_left e,e,Function.update_self]
    · rw [ite_eq_right e,Function.update_of_ne e]

/-- **A grouping junction after a strip inside a region** (Lemma 14.23): the junction and the ribbon between it and the
strip leave the region, the strip writing the far ribbon of the junction. -/
theorem junction_region (ws : WordProgram) (word : ℕ → Word) (B I : List ℕ) (R : List MacroVertex)
    (label legIn yIn yo y legOut e₀ aW : ℕ) (W : Word) (empty : ws.word e₀ = []) (hW : ws.word aW = W)
    (wyo : word yo = W) (wy : word y = W) (yB : y ∈ B ∨ y ∈ I) (ndI : I.Nodup)
    (ne : yo ≠ legIn ∧ yo ≠ yIn ∧ yo ≠ legOut ∧ yo ≠ y) (away : ∀ v ∈ R, yo ∉ v.2.map Prod.fst)
    (c : ℕ → List ℕ) (valid : ∀ e ∈ B, Valid A.dim (word e) (c e)) :
    regionValue A ws word (I ++ [yo]) (R ++ [stripNode label legIn yIn yo legOut,bundleNode e₀ aW yo [(y,false)]]) c =
      regionValue A ws word I (R ++ [stripNode label legIn yIn y legOut]) c := by
  have e := regionValue_replace A ws word B I [yo] [] R
    [stripNode label legIn yIn yo legOut,bundleNode e₀ aW yo [(y,false)]] [stripNode label legIn yIn y legOut] 1 ndI
    (fun v hv e he => by
      rcases he with he | he
      · rw [List.mem_singleton.mp he]; exact away v hv
      · exact absurd he List.not_mem_nil)
    (fun c' v' => by
      rw [one_mul]
      exact junction_after_strip A ws word label legIn yIn yo y legOut e₀ aW W empty hW wyo wy ne c'
        (wy ▸ v' y yB)) c valid
  rw [one_mul,List.append_nil] at e
  exact e

/-- The port list of renamed nodes is the renamed port list. -/
theorem portList_map_rename (σ : ℕ → ℕ) (R : List MacroVertex) :
    portList (R.map (renameNode σ)) = (portList R).map σ := by
  unfold portList
  simp [List.flatMap_map,List.map_flatMap,renameNode,Function.comp_def]

/-- **Renaming the summed ribbons of a region** (α-conversion): an involution of the names that fixes the other ports
of the region carries it to the renamed region over the renamed summed ribbons. -/
theorem regionValue_alpha (ws : WordProgram) (word word' : ℕ → Word) (I : List ℕ) (R : List MacroVertex)
    (σ : ℕ → ℕ) (invol : ∀ e, σ (σ e) = e) (words : ∀ e, e ∈ I ∨ e ∈ portList R → word' (σ e) = word e)
    (fixB : ∀ e ∈ portList R, e ∉ I → σ e = e) (c : ℕ → List ℕ) :
    regionValue A ws word I R c = regionValue A ws word' (I.map σ) (R.map (renameNode σ)) c := by
  have inj : Function.Injective σ := fun a b h => by rw [← invol a,h,invol b]
  have w'' : ∀ e, word (σ (σ e)) = word e := fun e => by rw [invol]
  have key : regionValue A ws (fun e => word (σ e)) (I.map σ) (R.map (renameNode σ)) (fun e => c (σ e)) =
      regionValue A ws word I R c := by
    unfold regionValue
    refine sumCol_rename inj A.dim word (fun e => word (σ e)) w'' _ _ (fun c₁ c₂ h => ?_) I c _
      (fun e => by simp only [invol])
    simp only [List.map_map]
    congr 1
    exact List.map_congr_left fun v _ => vertexTensor_rename (σ := σ) A ws word (fun e => word (σ e)) c₁ c₂ v w'' h
  rw [← key,regionValue_congr_word A ws (fun e => word (σ e)) word' (I.map σ) (R.map (renameNode σ))
    (fun e he => ?_) c]
  · refine (regionValue_eq_of_agree A ws (fun e => word (σ e)) _ _ c (fun e => c (σ e)) fun e he hp => ?_)
    rw [portList_map_rename] at hp
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    by_cases pI : p ∈ I
    · exact absurd (List.mem_map_of_mem pI) he
    · simp only [fixB p hp' pI]
  · rcases he with he | he
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      simp only [words p (Or.inl hp),invol]
    · rw [portList_map_rename] at he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      simp only [words p (Or.inr hp),invol]

end Junction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A strip on the stem of a corner is the host passage of the corner matrix** (Lemma 14.13): summed over the colour
of the leg between strip and corner, `Σ_λ h^W_{λρ}(t, s) C_λ = Γ^W_{t s}(C_ρ)` for the corner matrices `C` of the shore
`s` of the strip. -/
theorem strip_corner_hostBlock (sh : Bool) (W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (based : PathChain T.letterPath 1 W) (t s : List ℕ) (vt : Valid T.old.dim W t) (vs : Valid T.old.dim W s)
    (ρ α ξ : Fin T.q) :
    ∑ l : Fin T.q, wordBlock T.q (T.pass sh) W l.val ρ.val t s * T.cornerMat sh l.val α ξ =
      T.hostBlock W t s (T.cornerMat sh ρ.val) α ξ := by
  rw [T.hostBlock_apply_expand W t s _ α ξ]
  cases sh with
  | false =>
      simp only [T.cornerMat_false]
      exact T.stripP_hostPass W old based t s vt vs ρ α ξ
  | true =>
      simp only [T.cornerMat_true]
      exact T.stripQ_hostPass W old based t s vt vs ρ α ξ

omit [StarRing K] in
/-- A matrix times a matrix unit is a sum of matrix units scaled by a column. -/
theorem mul_single_eq_sum {m : ℕ} (C : Matrix (Fin m) (Fin m) K) (μ β : Fin m) :
    C * Matrix.single μ β 1 = ∑ i : Fin m, C i μ • Matrix.single i β 1 := by
  ext p r
  simp [Matrix.mul_apply,Matrix.single_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_ite,ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **The first corner leaves the segment of a host passage** (Theorem 14.10 and Lemma 14.13, `hostProduct`): the host
passage
`(h; yIn; h', b'; yOut; b)` of a word over a segment that starts with the corner `(r; h' → m)` of the shore `s`, summed
over `h'`, is the strip of the word on the stem of the corner (leg in `r`, leg out `ℓ`, wire from `yIn` to `y₁`), the
corner `(ℓ; h → x)` and the passage `(x; y₁; m, b'; yOut; b)` over the rest of the segment, summed over `ℓ`, `x` and
`y₁`. -/
theorem unfold_step (sh : Bool) (ws : WordProgram) (word : ℕ → Word) (W : Word) (r ℓ h h' m b' b x yIn y₁ yOut : ℕ)
    (distinct : [b,yOut,h,yIn,h',r,ℓ,x,y₁,m,b'].Nodup)
    (wr : word r = [(T.L.strand sh,false)]) (wℓ : word ℓ = [(T.L.strand sh,false)])
    (wh : word h = [(T.L.host,false)]) (wh' : word h' = [(T.L.host,false)]) (wm : word m = [(T.L.host,false)])
    (wb' : word b' = [(T.L.host,false)]) (wb : word b = [(T.L.host,false)]) (wx : word x = [(T.L.host,false)])
    (wIn : word yIn = W) (wOut : word yOut = W) (wY₁ : word y₁ = W)
    (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) (based : PathChain T.letterPath 1 W)
    (c : ℕ → List ℕ) (vIn : Valid T.alphabet.dim W (c yIn)) (vOut : Valid T.alphabet.dim W (c yOut))
    (ρ α μ β' β : Fin T.q) (cr : c r = [ρ.val]) (ch : c h = [α.val]) (cm : c m = [μ.val]) (cb' : c b' = [β'.val])
    (cb : c b = [β.val]) :
    regionValue T.alphabet ws word [h'] [hostPassNode T.hostPass ⟨h,h',b',b,yIn,yOut⟩,
        cornerNode (T.L.corner sh) r h' m] c =
      regionValue T.alphabet ws word [ℓ,x,y₁] [stripNode (T.strip sh) r yIn y₁ ℓ,
        cornerNode (T.L.corner sh) ℓ h x,hostPassNode T.hostPass ⟨x,m,b',b,y₁,yOut⟩] c := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨-,-,-,nbh',-,nbℓ,nbx,nby,-,-⟩,⟨-,-,noh',-,noℓ,nox,noy,-,-⟩,⟨-,nhh',-,nhℓ,nhx,nhy,-,-⟩,
    ⟨nih',-,niℓ,nix,niy,-,-⟩,⟨nh'r,-,-,-,nh'm,nh'b'⟩,⟨nrℓ,nrx,nry,-,-⟩,⟨nℓx,nℓy,nℓm,nℓb'⟩,
    ⟨nxy,nxm,nxb'⟩,⟨nym,nyb'⟩,-⟩ := distinct
  have oldT : Valid T.old.dim W (c yIn) := T.valid_old_dim old vIn
  have oldS : Valid T.old.dim W (c yOut) := T.valid_old_dim old vOut
  -- the left side: the passage applied to the corner column at the unit `E_{μβ'}`
  have left : regionValue T.alphabet ws word [h'] [hostPassNode T.hostPass ⟨h,h',b',b,yIn,yOut⟩,
      cornerNode (T.L.corner sh) r h' m] c =
      T.hostBlock W (c yIn) (c yOut) (T.cornerMat sh ρ.val * Matrix.single μ β' 1) α β := by
    unfold regionValue
    rw [T.sumCol_host_cons word h' wh']
    rw [mul_single_eq_sum,map_sum,Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    set c₂ := Function.update c h' [i.val] with hc₂
    have k : ∀ e, e ≠ h' → c₂ e = c e := fun e he => by rw [hc₂,Function.update_of_ne he]
    simp only [sumCol,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [T.vertexTensor_hostPass ws word c₂ ⟨h,h',b',b,yIn,yOut⟩ W wh wh' wb' wb wIn wOut α i β' β
        (by rw [k _ nhh']; exact ch) (by rw [hc₂,Function.update_self]) (by rw [k _ (Ne.symm nh'b')]; exact cb')
        (by rw [k _ nbh']; exact cb) (by rw [k _ nih']; exact valid_length vIn)
        (by rw [k _ noh']; exact valid_length vOut),
      T.corner_at ws word sh c₂ r h' m ρ.val i μ (by rw [k _ (Ne.symm nh'r)]; exact cr)
        (by rw [hc₂,Function.update_self]) (by rw [k _ (Ne.symm nh'm)]; exact cm)]
    simp only [k _ nih',k _ noh',map_smul,Matrix.smul_apply,smul_eq_mul,hostPassValue]
    ring
  -- the right side: the strip and the corner give the host passage of the corner matrix, then the host product
  have right : regionValue T.alphabet ws word [ℓ,x,y₁] [stripNode (T.strip sh) r yIn y₁ ℓ,
      cornerNode (T.L.corner sh) ℓ h x,hostPassNode T.hostPass ⟨x,m,b',b,y₁,yOut⟩] c =
      sumOver T.old.dim W (fun m₁ => (T.hostBlock W (c yIn) m₁ (T.cornerMat sh ρ.val) *
        T.hostBlock W m₁ (c yOut) (Matrix.single μ β' 1)) α β) := by
    unfold regionValue
    rw [T.sumCol_strand_cons word sh ℓ wℓ]
    simp only [T.sumCol_host_cons word x wx]
    have s1 : ∀ (f : (ℕ → List ℕ) → K) (c' : ℕ → List ℕ), sumCol T.alphabet.dim word [y₁] f c' =
        sumOver T.alphabet.dim W (fun l => f (Function.update c' y₁ l)) := fun f c' => by simp only [sumCol,wY₁]
    simp only [s1]
    have each : ∀ (l ξ : Fin T.q) (m₁ : List ℕ), Valid T.alphabet.dim W m₁ →
        ((([stripNode (T.strip sh) r yIn y₁ ℓ,cornerNode (T.L.corner sh) ℓ h x,
          hostPassNode T.hostPass ⟨x,m,b',b,y₁,yOut⟩].map (vertexTensor T.alphabet ws word
            (Function.update (Function.update (Function.update c ℓ [l.val]) x [ξ.val]) y₁ m₁)))).prod) =
        wordBlock T.q (T.pass sh) W l.val ρ.val (c yIn) m₁ * T.cornerMat sh l.val α ξ *
          T.hostPassValue W m₁ (c yOut) μ β' ξ β := by
      intro l ξ m₁ vm₁
      set c₃ := Function.update (Function.update (Function.update c ℓ [l.val]) x [ξ.val]) y₁ m₁ with hc₃
      have k : ∀ e, e ≠ ℓ → e ≠ x → e ≠ y₁ → c₃ e = c e := fun e e₁ e₂ e₃ => by
        rw [hc₃,Function.update_of_ne e₃,Function.update_of_ne e₂,Function.update_of_ne e₁]
      have cℓ : c₃ ℓ = [l.val] := by
        rw [hc₃,Function.update_of_ne nℓy,Function.update_of_ne nℓx,Function.update_self]
      have cx : c₃ x = [ξ.val] := by rw [hc₃,Function.update_of_ne nxy,Function.update_self]
      have cy : c₃ y₁ = m₁ := by rw [hc₃,Function.update_self]
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      rw [vertexTensor_strip T ws word c₃ sh r yIn y₁ ℓ W ρ.val l.val (c yIn) m₁ wr wℓ wIn wY₁
          (by rw [k _ nrℓ nrx nry]; exact cr) cℓ
          (k _ niℓ nix niy) cy (valid_length vIn) (valid_length vm₁),
        T.corner_at ws word sh c₃ ℓ h x l.val α ξ cℓ (by rw [k _ nhℓ nhx nhy]; exact ch) cx,
        T.vertexTensor_hostPass ws word c₃ ⟨x,m,b',b,y₁,yOut⟩ W wx wm wb' wb wY₁ wOut ξ μ β' β cx
          (by rw [k _ (Ne.symm nℓm) (Ne.symm nxm) (Ne.symm nym)]; exact cm)
          (by rw [k _ (Ne.symm nℓb') (Ne.symm nxb') (Ne.symm nyb')]; exact cb')
          (by rw [k _ nbℓ nbx nby]; exact cb)
          (by rw [cy]; exact valid_length vm₁)
          (by rw [k _ noℓ nox noy]; exact valid_length vOut)]
      simp only [cy,k _ noℓ nox noy]
      ring
    calc ∑ l : Fin T.q, ∑ ξ : Fin T.q, sumOver T.alphabet.dim W (fun m₁ =>
          ((([stripNode (T.strip sh) r yIn y₁ ℓ,cornerNode (T.L.corner sh) ℓ h x,
            hostPassNode T.hostPass ⟨x,m,b',b,y₁,yOut⟩].map (vertexTensor T.alphabet ws word
              (Function.update (Function.update (Function.update c ℓ [l.val]) x [ξ.val]) y₁ m₁)))).prod))
        = ∑ l : Fin T.q, ∑ ξ : Fin T.q, sumOver T.alphabet.dim W (fun m₁ =>
            wordBlock T.q (T.pass sh) W l.val ρ.val (c yIn) m₁ * T.cornerMat sh l.val α ξ *
              T.hostPassValue W m₁ (c yOut) μ β' ξ β) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ξ _ =>
            sumOver_congr _ _ fun m₁ vm₁ => each l ξ m₁ vm₁
      _ = sumOver T.old.dim W (fun m₁ => ∑ ξ : Fin T.q,
            (∑ l : Fin T.q, wordBlock T.q (T.pass sh) W l.val ρ.val (c yIn) m₁ * T.cornerMat sh l.val α ξ) *
              T.hostPassValue W m₁ (c yOut) μ β' ξ β) := by
          rw [← T.sumOver_old_dim W old]
          simp only [← sumOver_finset_sum_gen]
          refine sumOver_congr _ _ fun m₁ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ξ _ => by rw [Finset.sum_mul]
      _ = _ := sumOver_congr _ _ fun m₁ vm₁ => by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun ξ _ => by
            rw [T.strip_corner_hostBlock sh W old based (c yIn) m₁ oldT vm₁ ρ α ξ,hostPassValue]
  rw [left,right,← sumOver_matrix_apply,← T.hostProduct W old based (c yIn) (c yOut) oldT oldS]

/-- **The first corner leaves the segment, through a junction** (Theorem 14.10 and Lemma 14.23):
`unfold_step` with the outer `Y`
ribbon of the strip written into a grouping junction which passes the word on to the passage over the rest of the
segment. -/
theorem unfold_stepJ (sh : Bool) (ws : WordProgram) (word : ℕ → Word) (W : Word) (e₀ aW : ℕ)
    (empty : ws.word e₀ = []) (hW : ws.word aW = W) (r ℓ h h' m b' b x yIn yo y₁ yOut : ℕ)
    (distinct : [b,yOut,h,yIn,h',r,ℓ,x,yo,y₁,m,b'].Nodup)
    (wr : word r = [(T.L.strand sh,false)]) (wℓ : word ℓ = [(T.L.strand sh,false)])
    (wh : word h = [(T.L.host,false)]) (wh' : word h' = [(T.L.host,false)]) (wm : word m = [(T.L.host,false)])
    (wb' : word b' = [(T.L.host,false)]) (wb : word b = [(T.L.host,false)]) (wx : word x = [(T.L.host,false)])
    (wIn : word yIn = W) (wOut : word yOut = W) (wyo : word yo = W) (wY₁ : word y₁ = W)
    (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) (based : PathChain T.letterPath 1 W)
    (c : ℕ → List ℕ) (vIn : Valid T.alphabet.dim W (c yIn)) (vOut : Valid T.alphabet.dim W (c yOut))
    (ρ α μ β' β : Fin T.q) (cr : c r = [ρ.val]) (ch : c h = [α.val]) (cm : c m = [μ.val]) (cb' : c b' = [β'.val])
    (cb : c b = [β.val]) :
    regionValue T.alphabet ws word [h'] [hostPassNode T.hostPass ⟨h,h',b',b,yIn,yOut⟩,
        cornerNode (T.L.corner sh) r h' m] c =
      regionValue T.alphabet ws word [ℓ,x,yo,y₁] [stripNode (T.strip sh) r yIn yo ℓ,bundleNode e₀ aW yo [(y₁,false)],
        cornerNode (T.L.corner sh) ℓ h x,hostPassNode T.hostPass ⟨x,m,b',b,y₁,yOut⟩] c := by
  have nd := distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,List.nodup_nil,and_true] at nd
  obtain ⟨⟨-,-,-,-,-,-,-,nbo,-,-,-⟩,⟨-,-,-,-,-,-,noo,-,-,-⟩,⟨-,-,-,-,-,nho,-,-,-⟩,⟨-,-,-,-,nio,-,-,-⟩,
    ⟨-,-,-,nh'o,-,-,-⟩,⟨-,-,nro,-,-,-⟩,⟨-,noℓ,-,-,-⟩,⟨nxo,-,-,-⟩,⟨noy,nom,nob'⟩,-⟩ := nd
  have d' : [b,yOut,h,yIn,h',r,ℓ,x,y₁,m,b'].Nodup :=
    distinct.sublist (by
      refine .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ ?_))))))))
      exact List.Sublist.refl _)
  rw [T.unfold_step sh ws word W r ℓ h h' m b' b x yIn y₁ yOut d' wr wℓ wh wh' wm wb' wb wx wIn wOut wY₁ old based
    c vIn vOut ρ α μ β' β cr ch cm cb' cb]
  have ndI : [ℓ,x,y₁].Nodup := d'.sublist (by
    refine .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ ?_))))))))
    exact List.nil_sublist _)
  have permI : [ℓ,x,yo,y₁].Perm ([ℓ,x,y₁] ++ [yo]) := by
    simp only [List.cons_append,List.nil_append]
    exact .cons _ (.cons _ (.swap _ _ _))
  have ndI4 : [ℓ,x,yo,y₁].Nodup := distinct.sublist (by
    refine .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
      (.cons_cons _ ?_)))))))))
    exact List.nil_sublist _)
  have J := junction_region T.alphabet ws word [] [ℓ,x,y₁]
    [cornerNode (T.L.corner sh) ℓ h x,hostPassNode T.hostPass ⟨x,m,b',b,y₁,yOut⟩] (T.strip sh) r yIn yo y₁ ℓ e₀ aW W
    empty hW wyo wY₁ (Or.inr (by simp)) ndI ⟨Ne.symm nro,Ne.symm nio,Ne.symm noℓ,noy⟩
    (fun v hv => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · simp [cornerNode,Ne.symm noℓ,Ne.symm nho,Ne.symm nxo]
      · simp [hostPassNode,Ne.symm nxo,nom,nob',Ne.symm nbo,noy,Ne.symm noo])
    c (fun e he => absurd he List.not_mem_nil)
  exact ((regionValue_perm_internal T.alphabet ws word _ permI ndI4 c).trans
    ((regionValue_perm_nodes T.alphabet ws word _ (List.perm_append_comm (l₁ := [_,_]) (l₂ := [_,_])) c).trans
      (J.trans (regionValue_perm_nodes T.alphabet ws word _ (List.perm_append_comm (l₁ := [_,_]) (l₂ := [_])) c)))).symm

end ReplayTable

/-- A corner of the segment of a host passage with the names its unfolding writes (Theorem 14.10):
its shore, the leg `r`
it reads, the host ribbon `out` it writes, the new leg `ℓ` between the strip and the corner, the new host ribbon `x`
the corner writes after the unfolding, the outer `Y` ribbon `yo` of its strip and the ribbon `y` the junction writes
for the strip of the next corner. -/
structure SegTerm where
  shore : Bool
  r : ℕ
  out : ℕ
  ℓ : ℕ
  x : ℕ
  yo : ℕ
  y : ℕ

/-- The names of a corner of a segment and of its unfolding. -/
def SegTerm.names (t : SegTerm) : List ℕ := [t.r,t.ℓ,t.x,t.yo,t.y,t.out]

/-- After the unfolding the corner writes its own host ribbon again. -/
def SegTerm.xOut (t : SegTerm) : SegTerm := ⟨t.shore,t.r,t.out,t.ℓ,t.out,t.yo,t.y⟩

/-- The names of the terms with changed outputs are names of the terms. -/
theorem names_xOut_sub : ∀ (ts : List SegTerm), ∀ e ∈ (ts.map SegTerm.xOut).flatMap SegTerm.names,
    e ∈ ts.flatMap SegTerm.names := by
  intro ts e he
  obtain ⟨u,hu,he⟩ := List.mem_flatMap.mp he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  refine List.mem_flatMap.mpr ⟨t,ht,?_⟩
  simp only [SegTerm.names,SegTerm.xOut,List.mem_cons,List.not_mem_nil,or_false] at he ⊢
  rcases he with h | h | h | h | h | h <;> simp [h]

/-- The corners of a segment, the first reading `start`. -/
def segCorners (L : PhysicalLabels) : ℕ → List SegTerm → List MacroVertex
  | _, [] => []
  | start, t :: ts => cornerNode (L.corner t.shore) t.r start t.out :: segCorners L t.out ts

/-- The last host ribbon of a segment that starts at `start`. -/
def segFinish (start : ℕ) (ts : List SegTerm) : ℕ := (ts.getLast?.map SegTerm.out).getD start

/-- The segment finish of a list of at least two terms is the segment finish of its tail started at
    the output of the first term. -/
theorem segFinish_cons_cons (start : ℕ) (t t' : SegTerm) (ts : List SegTerm) :
    segFinish start (t :: t' :: ts) = segFinish t.out (t' :: ts) := by
  unfold segFinish
  rw [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (List.cons_ne_nil t' ts)]
  rfl

/-- The segment finish of a nonempty list is an output of its terms. -/
theorem segFinish_mem : ∀ (start : ℕ) (ts : List SegTerm), ts ≠ [] → segFinish start ts ∈ ts.map SegTerm.out
  | _, [], ne => absurd rfl ne
  | _, [t], _ => by simp [segFinish]
  | start, t :: t' :: ts, _ => by
      rw [segFinish_cons_cons]
      exact List.mem_cons_of_mem _ (segFinish_mem t.out (t' :: ts) (List.cons_ne_nil _ _))

/-- No corner before the last one writes the last host ribbon of the segment. -/
theorem out_ne_finish : ∀ (start : ℕ) (ts : List SegTerm), (ts.map SegTerm.out).Nodup →
    ∀ t ∈ ts.dropLast, t.out ≠ segFinish start ts
  | _, [], _, _, ht => absurd ht (by simp)
  | _, [_], _, _, ht => absurd ht (by simp)
  | start, t :: t' :: ts, nd, u, hu => by
      rw [segFinish_cons_cons]
      rw [List.dropLast_cons_cons] at hu
      have nd' := List.nodup_cons.mp nd
      rcases List.mem_cons.mp hu with h | hu
      · intro h'
        rw [h] at h'
        have fm := segFinish_mem t.out (t' :: ts) (List.cons_ne_nil _ _)
        rw [← h'] at fm
        exact nd'.1 fm
      · exact out_ne_finish t.out (t' :: ts) nd'.2 u hu

/-- The new and the summed ribbons of a segment: the legs of the corners after the unfolding, the host ribbons and the
`Y` ribbons of the strips and junctions. -/
def segInner (ts : List SegTerm) : List ℕ := ts.flatMap fun t => [t.ℓ,t.x,t.yo,t.y,t.out]

/-- An output of the terms is an inner name of the segment. -/
theorem out_mem_segInner {ts : List SegTerm} {e : ℕ} (he : e ∈ ts.map SegTerm.out) : e ∈ segInner ts := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  exact List.mem_flatMap.mpr ⟨t,ht,by simp⟩

/-- An inner name of the segment is a name of its terms. -/
theorem segInner_sub_names {ts : List SegTerm} {e : ℕ} (he : e ∈ segInner ts) : e ∈ ts.flatMap SegTerm.names := by
  obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp he
  refine List.mem_flatMap.mpr ⟨t,ht,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  simp only [SegTerm.names,List.mem_cons,List.not_mem_nil,or_false]
  rcases he with h | h | h | h | h <;> simp [h]

/-- The ports of the corners of a segment: the start, the legs and the host ribbons of the corners. -/
theorem segCorners_ports (L : PhysicalLabels) : ∀ (start : ℕ) (ts : List SegTerm), ∀ v ∈ segCorners L start ts,
    ∀ p ∈ v.2, p.1 = start ∨ p.1 ∈ ts.flatMap SegTerm.names
  | _, [], v, hv, _, _ => absurd hv List.not_mem_nil
  | start, t :: ts, v, hv, p, hp => by
      rcases List.mem_cons.mp hv with rfl | hv
      · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact Or.inr (List.mem_append_left _ (by simp [SegTerm.names]))
        · exact Or.inl rfl
        · exact Or.inr (List.mem_append_left _ (by simp [SegTerm.names]))
      · rcases segCorners_ports L t.out ts v hv p hp with h | h
        · exact Or.inr (List.mem_append_left _ (by simp [SegTerm.names,h]))
        · exact Or.inr (List.mem_append_right _ h)

/-- The ribbons summed in the unfolded segment: the leg, host, outer and inner `Y` ribbons written at every corner but
the last, the leg and the outer `Y` ribbon at the last. -/
def unfoldInner : List SegTerm → List ℕ
  | [] => []
  | [t] => [t.ℓ,t.yo]
  | t :: t' :: ts => [t.ℓ,t.x,t.yo,t.y] ++ unfoldInner (t' :: ts)

/-- The inner names of unfolding are fields of the terms. -/
theorem unfoldInner_fields : ∀ (ts : List SegTerm), ∀ e ∈ unfoldInner ts,
    (∃ t ∈ ts, e = t.ℓ ∨ e = t.yo) ∨ (∃ t ∈ ts.dropLast, e = t.x ∨ e = t.y)
  | [], _, he => absurd he List.not_mem_nil
  | [t], e, he => by
      simp only [unfoldInner,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact Or.inl ⟨t,List.mem_singleton_self _,Or.inl rfl⟩
      · exact Or.inl ⟨t,List.mem_singleton_self _,Or.inr rfl⟩
  | t :: t' :: ts, e, he => by
      have tIn : t ∈ (t :: t' :: ts).dropLast := by simp
      have drop : ∀ u ∈ (t' :: ts).dropLast, u ∈ (t :: t' :: ts).dropLast := fun u hu => by
        rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hu
      rcases List.mem_append.mp he with he | he
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨t,List.mem_cons_self,Or.inl rfl⟩
        · exact Or.inr ⟨t,tIn,Or.inl rfl⟩
        · exact Or.inl ⟨t,List.mem_cons_self,Or.inr rfl⟩
        · exact Or.inr ⟨t,tIn,Or.inr rfl⟩
      · rcases unfoldInner_fields (t' :: ts) e he with ⟨u,hu,h⟩ | ⟨u,hu,h⟩
        · exact Or.inl ⟨u,List.mem_cons_of_mem _ hu,h⟩
        · exact Or.inr ⟨u,drop u hu,h⟩

/-- The inner names of unfolding with changed outputs are inner names of the segment. -/
theorem unfoldInner_xOut_sub (ts : List SegTerm) : ∀ e ∈ unfoldInner (ts.map SegTerm.xOut), e ∈ segInner ts := by
  intro e he
  rcases unfoldInner_fields _ e he with ⟨u,hu,h⟩ | ⟨u,hu,h⟩
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    refine List.mem_flatMap.mpr ⟨t,ht,?_⟩
    simp only [SegTerm.xOut] at h
    rcases h with h | h <;> simp [h]
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_of_mem_dropLast hu)
    refine List.mem_flatMap.mpr ⟨t,ht,?_⟩
    simp only [SegTerm.xOut] at h
    rcases h with h | h <;> simp [h]

/-- The legs and outer `Y` ribbons of all corners, the host and junction ribbons of all corners but the last, are
summed in the unfolded segment. -/
theorem mem_unfoldInner : ∀ (ts : List SegTerm), (∀ t ∈ ts, t.ℓ ∈ unfoldInner ts ∧ t.yo ∈ unfoldInner ts) ∧
    ∀ t ∈ ts.dropLast, t.x ∈ unfoldInner ts ∧ t.y ∈ unfoldInner ts
  | [] => ⟨fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h (by simp)⟩
  | [t] => ⟨fun u hu => by rw [List.mem_singleton.mp hu]; simp [unfoldInner],fun _ h => absurd h (by simp)⟩
  | t :: t' :: ts => by
      obtain ⟨ih₁,ih₂⟩ := mem_unfoldInner (t' :: ts)
      refine ⟨fun u hu => ?_,fun u hu => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hu
        · simp [unfoldInner]
        · exact ⟨List.mem_append_right _ (ih₁ u hu).1,List.mem_append_right _ (ih₁ u hu).2⟩
      · rw [List.dropLast_cons_cons] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · simp [unfoldInner]
        · exact ⟨List.mem_append_right _ (ih₂ u hu).1,List.mem_append_right _ (ih₂ u hu).2⟩

/-- **Names of two kinds are apart along a segment with distinct names**: if at every corner the names of the first
kind are not of the second kind, no name of the first kind at one corner is of the second kind at another. -/
theorem names_apart (P Q : SegTerm → List ℕ) (hP : ∀ t, ∀ e ∈ P t, e ∈ t.names) (hQ : ∀ t, ∀ e ∈ Q t, e ∈ t.names)
    (hPQ : ∀ t, t.names.Nodup → ∀ e ∈ P t, e ∉ Q t) : ∀ (ts : List SegTerm), (ts.flatMap SegTerm.names).Nodup →
      ∀ t ∈ ts, ∀ u ∈ ts, ∀ e ∈ P t, e ∉ Q u
  | [], _, t, ht, _, _, _, _ => absurd ht List.not_mem_nil
  | t₀ :: ts, nd, t, ht, u, hu, e, he => by
      have nd' := List.nodup_append.mp (show (t₀.names ++ ts.flatMap SegTerm.names).Nodup from nd)
      rcases List.mem_cons.mp ht with h₁ | ht <;> rcases List.mem_cons.mp hu with h₂ | hu
      · rw [h₁] at he; rw [h₂]; exact hPQ t₀ nd'.1 e he
      · rw [h₁] at he
        exact fun hq => nd'.2.2 e (hP t₀ e he) e (List.mem_flatMap.mpr ⟨u,hu,hQ u e hq⟩) rfl
      · rw [h₂]
        exact fun hq => nd'.2.2 e (hQ t₀ e hq) e (List.mem_flatMap.mpr ⟨t,ht,hP t e he⟩) rfl
      · exact names_apart P Q hP hQ hPQ ts nd'.2.1 t ht u hu e he

/-- In a segment with distinct names no other name of a corner is a host ribbon written by a corner. -/
theorem names_out_apart : ∀ (ts : List SegTerm), (ts.flatMap SegTerm.names).Nodup →
    ∀ t ∈ ts, ∀ u ∈ ts, ∀ e ∈ [t.r,t.ℓ,t.x,t.yo,t.y], e ≠ u.out
  | [], _, t, ht, _, _, _, _ => absurd ht List.not_mem_nil
  | t₀ :: ts, nd, t, ht, u, hu, e, he => by
      have nd' := List.nodup_append.mp (show (t₀.names ++ ts.flatMap SegTerm.names).Nodup from nd)
      have own : ∀ e ∈ [t₀.r,t₀.ℓ,t₀.x,t₀.yo,t₀.y], e ≠ t₀.out := fun e he =>
        (List.nodup_append.mp (show ([t₀.r,t₀.ℓ,t₀.x,t₀.yo,t₀.y] ++ [t₀.out]).Nodup from nd'.1)).2.2 e he t₀.out
          (List.mem_singleton_self _)
      have in_names : ∀ e ∈ [t₀.r,t₀.ℓ,t₀.x,t₀.yo,t₀.y], e ∈ t₀.names := fun e he => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with h | h | h | h | h <;> simp [SegTerm.names,h]
      have restNames : ∀ v ∈ ts, ∀ e ∈ [v.r,v.ℓ,v.x,v.yo,v.y,v.out], e ∈ ts.flatMap SegTerm.names :=
        fun v hv e he => List.mem_flatMap.mpr ⟨v,hv,by simpa [SegTerm.names] using he⟩
      rcases List.mem_cons.mp ht with h₁ | ht <;> rcases List.mem_cons.mp hu with h₂ | hu
      · rw [h₁] at he; rw [h₂]; exact own e he
      · rw [h₁] at he; exact nd'.2.2 e (in_names e he) u.out (restNames u hu u.out (by simp))
      · rw [h₂]
        exact fun h => nd'.2.2 t₀.out (by simp [SegTerm.names]) e (restNames t ht e (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he ⊢
          rcases he with h' | h' | h' | h' | h' <;> simp [h'])) h.symm
      · exact names_out_apart ts nd'.2.1 t ht u hu e he

/-- The inner names of unfolding are names of the terms. -/
theorem unfoldInner_sub : ∀ (ts : List SegTerm), ∀ e ∈ unfoldInner ts, e ∈ ts.flatMap SegTerm.names
  | [], _, he => absurd he List.not_mem_nil
  | [t], e, he => by
      simp only [unfoldInner,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl <;> simp [SegTerm.names]
  | t :: t' :: ts, e, he => by
      rcases List.mem_append.mp he with he | he
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [SegTerm.names]
      · exact List.mem_append_right _ (unfoldInner_sub (t' :: ts) e he)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The unfolded segment** (Theorem 14.10): every corner with the strip of the word on its stem
and a grouping junction
after the strip; the corners read the host ribbons from `h` on and the last one writes `b`; the wire runs from `yIn`
through the strips and junctions to `yOut`. -/
def unfoldNodes (e₀ aW : ℕ) : ℕ → ℕ → ℕ → ℕ → List SegTerm → List MacroVertex
  | _, _, _, _, [] => []
  | h, yIn, b, yOut, [t] =>
      [stripNode (T.strip t.shore) t.r yIn t.yo t.ℓ,bundleNode e₀ aW t.yo [(yOut,false)],
        cornerNode (T.L.corner t.shore) t.ℓ h b]
  | h, yIn, b, yOut, t :: t' :: ts =>
      [stripNode (T.strip t.shore) t.r yIn t.yo t.ℓ,bundleNode e₀ aW t.yo [(t.y,false)],
        cornerNode (T.L.corner t.shore) t.ℓ h t.x] ++ unfoldNodes e₀ aW t.x t.y b yOut (t' :: ts)

/-- The ports of the unfolded segment: its four ends and the names of its corners. -/
theorem unfoldNodes_ports (e₀ aW : ℕ) : ∀ (h yIn b yOut : ℕ) (ts : List SegTerm),
    ∀ v ∈ T.unfoldNodes e₀ aW h yIn b yOut ts, ∀ p ∈ v.2,
      p.1 = h ∨ p.1 = yIn ∨ p.1 = b ∨ p.1 = yOut ∨ p.1 ∈ ts.flatMap SegTerm.names
  | _, _, _, _, [], v, hv, _, _ => absurd hv List.not_mem_nil
  | h, yIn, b, yOut, [t], v, hv, p, hp => by
      simp only [unfoldNodes,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> simp [SegTerm.names]
      · simp only [bundleNode,List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,List.map_nil,
          List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl <;> simp [SegTerm.names]
      · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl <;> simp [SegTerm.names]
  | h, yIn, b, yOut, t :: t' :: ts, v, hv, p, hp => by
      rcases List.mem_append.mp hv with hv | hv
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl | rfl
        · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> simp [SegTerm.names]
        · simp only [bundleNode,List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,List.map_nil,
            List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl | rfl <;> simp [SegTerm.names]
        · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl | rfl | rfl <;> simp [SegTerm.names]
      · rcases unfoldNodes_ports e₀ aW t.x t.y b yOut (t' :: ts) v hv p hp with h₁ | h₁ | h₁ | h₁ | h₁
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [SegTerm.names,h₁]))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [SegTerm.names,h₁]))))
        · exact Or.inr (Or.inr (Or.inl h₁))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h₁)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_append_right _ h₁))))

/-- The ports of the unfolded segment, finely: its four ends, the legs and outer `Y` ribbons of all corners, the host
and junction ribbons of all corners but the last. -/
theorem unfoldNodes_ports_fine (e₀ aW : ℕ) : ∀ (h yIn b yOut : ℕ) (ts : List SegTerm),
    ∀ v ∈ T.unfoldNodes e₀ aW h yIn b yOut ts, ∀ p ∈ v.2,
      p.1 = h ∨ p.1 = yIn ∨ p.1 = b ∨ p.1 = yOut ∨ (∃ t ∈ ts, p.1 = t.r ∨ p.1 = t.ℓ ∨ p.1 = t.yo) ∨
        (∃ t ∈ ts.dropLast, p.1 = t.x ∨ p.1 = t.y)
  | _, _, _, _, [], v, hv, _, _ => absurd hv List.not_mem_nil
  | h, yIn, b, yOut, [t], v, hv, p, hp => by
      simp only [unfoldNodes,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,List.mem_singleton_self _,Or.inl rfl⟩))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,List.mem_singleton_self _,Or.inr (Or.inl rfl)⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,List.mem_singleton_self _,Or.inr (Or.inr rfl)⟩))))
      · simp only [bundleNode,List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,List.map_nil,
          List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,List.mem_singleton_self _,Or.inr (Or.inr rfl)⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,List.mem_singleton_self _,Or.inr (Or.inl rfl)⟩))))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
  | h, yIn, b, yOut, t :: t' :: ts, v, hv, p, hp => by
      have tIn : t ∈ (t :: t' :: ts).dropLast := by simp
      rcases List.mem_append.mp hv with hv | hv
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl | rfl
        · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,List.mem_cons_self,Or.inl rfl⟩))))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,List.mem_cons_self,Or.inr (Or.inl rfl)⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,List.mem_cons_self,Or.inr (Or.inr rfl)⟩))))
        · simp only [bundleNode,List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,List.map_nil,
            List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,List.mem_cons_self,Or.inr (Or.inr rfl)⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t,tIn,Or.inr rfl⟩))))
        · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,List.mem_cons_self,Or.inr (Or.inl rfl)⟩))))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t,tIn,Or.inl rfl⟩))))
      · have drop : ∀ u ∈ (t' :: ts).dropLast, u ∈ (t :: t' :: ts).dropLast := fun u hu => by
          rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hu
        rcases unfoldNodes_ports_fine e₀ aW t.x t.y b yOut (t' :: ts) v hv p hp with
          h₁ | h₁ | h₁ | h₁ | ⟨u,hu,h₁⟩ | ⟨u,hu,h₁⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t,tIn,Or.inl h₁⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t,tIn,Or.inr h₁⟩))))
        · exact Or.inr (Or.inr (Or.inl h₁))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h₁)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u,List.mem_cons_of_mem _ hu,h₁⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u,drop u hu,h₁⟩))))

/-- **The unfolded segment under a renaming that fixes its own ribbons**: only its four ends are renamed (the host
ribbon and the junction ribbon of the last corner are not written by it). -/
theorem unfoldNodes_rename_fix (e₀ aW : ℕ) (σ : ℕ → ℕ) : ∀ (h yIn b yOut : ℕ) (ts : List SegTerm),
    (∀ t ∈ ts, σ t.r = t.r ∧ σ t.ℓ = t.ℓ ∧ σ t.yo = t.yo) → (∀ t ∈ ts.dropLast, σ t.x = t.x ∧ σ t.y = t.y) →
    (T.unfoldNodes e₀ aW h yIn b yOut ts).map (renameNode σ) = T.unfoldNodes e₀ aW (σ h) (σ yIn) (σ b) (σ yOut) ts
  | _, _, _, _, [], _, _ => rfl
  | h, yIn, b, yOut, [t], fix, _ => by
      obtain ⟨fr,fℓ,fyo⟩ := fix t (List.mem_singleton_self _)
      simp [unfoldNodes,renameNode,stripNode,bundleNode,cornerNode,fr,fℓ,fyo]
  | h, yIn, b, yOut, t :: t' :: ts, fix, fixXY => by
      obtain ⟨fr,fℓ,fyo⟩ := fix t List.mem_cons_self
      obtain ⟨fx,fy⟩ := fixXY t (by simp)
      have ih := unfoldNodes_rename_fix e₀ aW σ t.x t.y b yOut (t' :: ts)
        (fun u hu => fix u (List.mem_cons_of_mem _ hu))
        (fun u hu => fixXY u (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hu))
      rw [fx,fy] at ih
      simp only [unfoldNodes,List.map_append,ih]
      simp [renameNode,stripNode,bundleNode,cornerNode,fr,fℓ,fyo,fx,fy]

/-- The summed ribbons of the unfolded segment under a renaming that fixes them. -/
theorem unfoldInner_rename_fix (σ : ℕ → ℕ) : ∀ (ts : List SegTerm),
    (∀ t ∈ ts, σ t.ℓ = t.ℓ ∧ σ t.yo = t.yo) → (∀ t ∈ ts.dropLast, σ t.x = t.x ∧ σ t.y = t.y) →
    (unfoldInner ts).map σ = unfoldInner ts
  | [], _, _ => rfl
  | [t], fix, _ => by
      obtain ⟨fℓ,fyo⟩ := fix t (List.mem_singleton_self _)
      simp [unfoldInner,fℓ,fyo]
  | t :: t' :: ts, fix, fixXY => by
      obtain ⟨fℓ,fyo⟩ := fix t List.mem_cons_self
      obtain ⟨fx,fy⟩ := fixXY t (by simp)
      have ih := unfoldInner_rename_fix σ (t' :: ts) (fun u hu => fix u (List.mem_cons_of_mem _ hu))
        (fun u hu => fixXY u (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hu))
      simp only [unfoldInner,List.map_append,ih]
      simp [fℓ,fyo,fx,fy]

/-- `strip_hostPass_region` with its names listed in the order of a segment. -/
theorem strip_hostPass_region' (s : Bool) (ws : WordProgram) (word : ℕ → Word) (r ℓ h b h' b' yIn yOut : ℕ)
    (distinct : [b,yOut,h,yIn,h',r,ℓ,b'].Nodup)
    (wr : word r = [(T.L.strand s,false)]) (wℓ : word ℓ = [(T.L.strand s,false)])
    (wh : word h = [(T.L.host,false)]) (wb : word b = [(T.L.host,false)])
    (wh' : word h' = [(T.L.host,false)]) (wb' : word b' = [(T.L.host,false)])
    (wY : word yOut = word yIn) (old : ∀ a ∈ word yIn, a.1 ∈ T.oldLetters)
    (based : PathChain T.letterPath 1 (word yIn))
    (c : ℕ → List ℕ) (vIn : Valid T.alphabet.dim (word yIn) (c yIn)) (vOut : Valid T.alphabet.dim (word yIn) (c yOut))
    (t a bb : Fin T.q) (cr : c r = [t.val]) (ch : c h = [a.val]) (cb : c b = [bb.val]) :
    regionValue T.alphabet ws word [ℓ] [stripNode (T.strip s) r yIn yOut ℓ, cornerNode (T.L.corner s) ℓ h b] c =
      regionValue T.alphabet ws word [h',b']
        [cornerNode (T.L.corner s) r h' b', hostPassNode T.hostPass ⟨h,h',b',b,yIn,yOut⟩] c := by
  refine T.strip_hostPass_region s ws word r ℓ h b h' b' yIn yOut ?_ wr wℓ wh wb wh' wb' wY old based c vIn vOut
    t a bb cr ch cb
  have d := distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at d ⊢
  obtain ⟨⟨by',bh,bi,bh',br,bℓ,bb'⟩,⟨oh,oi,oh',or',oℓ,ob'⟩,⟨hi,hh',hr,hℓ,hb'⟩,⟨ih',ir,iℓ,ib'⟩,⟨h'r,h'ℓ,h'b'⟩,
    ⟨rℓ,rb'⟩,ℓb'⟩ := d
  exact ⟨⟨Ne.symm bh,hr,hℓ,hi,Ne.symm oh,hh',hb'⟩,⟨br,bℓ,bi,by',bh',bb'⟩,
    ⟨rℓ,Ne.symm ir,Ne.symm or',Ne.symm h'r,rb'⟩,⟨Ne.symm iℓ,Ne.symm oℓ,Ne.symm h'ℓ,ℓb'⟩,⟨Ne.symm oi,ih',ib'⟩,
    ⟨oh',ob'⟩,h'b'⟩

end ReplayTable

/-- The outputs of the terms form a sublist of their names. -/
theorem outs_sublist : ∀ ts : List SegTerm, (ts.map SegTerm.out).Sublist (ts.flatMap SegTerm.names)
  | [] => List.Sublist.slnil
  | t :: ts => by
      simp only [List.map_cons,List.flatMap_cons,SegTerm.names,List.cons_append,List.nil_append]
      exact .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (outs_sublist ts))))))

/-- A member of either side of a list without repeats differs from the middle entry. -/
theorem ne_of_nodup_mid {l₁ l₂ : List ℕ} {a e : ℕ} (nd : (l₁ ++ a :: l₂).Nodup) (he : e ∈ l₁ ∨ e ∈ l₂) :
    e ≠ a := by
  intro h
  subst h
  rcases he with he | he
  · exact (List.nodup_append.mp nd).2.2 e he e List.mem_cons_self rfl
  · exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 he

/-- The `r` fields of the terms form a sublist of their names. -/
theorem rs_sublist : ∀ ts : List SegTerm, (ts.map SegTerm.r).Sublist (ts.flatMap SegTerm.names)
  | [] => List.Sublist.slnil
  | t :: ts => by
      simp only [List.map_cons,List.flatMap_cons,SegTerm.names,List.cons_append,List.nil_append]
      exact .cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (rs_sublist ts))))))

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A one-letter word read at a valid colouring is one colour. -/
theorem colour_of_valid (word : ℕ → Word) (c : ℕ → List ℕ) (e a : ℕ) (v : Valid T.alphabet.dim (word e) (c e))
    (we : word e = [(a,false)]) (hq : T.alphabet.dim a = T.q) : ∃ i : Fin T.q, c e = [i.val] := by
  rw [we] at v
  obtain ⟨i,ci,hi⟩ := valid_single T.alphabet.dim v
  exact ⟨⟨i,hq ▸ hi⟩,ci⟩

/-- **A host passage over a segment of corners unfolds into strips** (Theorem 14.10: a presentation with no persistent
host passages): the passage `(h; yIn; start, finish; yOut; b)` with the corners of its segment, summed over the host
ribbons of the segment, is the unfolded segment summed over its new ribbons: every corner with one strip of the word
on its stem and one grouping junction after the strip. -/
theorem unfold_segment (ws : WordProgram) (word : ℕ → Word) (W : Word) (e₀ aW : ℕ) (empty : ws.word e₀ = [])
    (hW : ws.word aW = W) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) (based : PathChain T.letterPath 1 W) :
    ∀ (ts : List SegTerm) (h start b yIn yOut : ℕ) (c : ℕ → List ℕ), ts ≠ [] →
      (b :: yOut :: h :: yIn :: start :: ts.flatMap SegTerm.names).Nodup →
      (∀ t ∈ ts, word t.r = [(T.L.strand t.shore,false)] ∧ word t.ℓ = [(T.L.strand t.shore,false)] ∧
        word t.out = [(T.L.host,false)] ∧ word t.yo = W) →
      (∀ t ∈ ts.dropLast, word t.x = [(T.L.host,false)] ∧ word t.y = W) →
      word h = [(T.L.host,false)] → word b = [(T.L.host,false)] → word start = [(T.L.host,false)] →
      word yIn = W → word yOut = W →
      (∀ e ∈ h :: b :: yIn :: yOut :: ts.map SegTerm.r, Valid T.alphabet.dim (word e) (c e)) →
      regionValue T.alphabet ws word (start :: ts.map SegTerm.out)
          (hostPassNode T.hostPass ⟨h,start,segFinish start ts,b,yIn,yOut⟩ :: segCorners T.L start ts) c =
        regionValue T.alphabet ws word (unfoldInner (ts.map SegTerm.xOut))
          (T.unfoldNodes e₀ aW h yIn b yOut (ts.map SegTerm.xOut)) c
  | [], _, _, _, _, _, _, ne, _, _, _, _, _, _, _, _, _ => absurd rfl ne
  | [t], h, start, b, yIn, yOut, c, _, nd, wt, _, wh, wb, wst, wIn, wOut, vB => by
      obtain ⟨wr,wℓ,wo,wyo⟩ := wt t (List.mem_singleton_self _)
      obtain ⟨ρ,cr⟩ := T.colour_of_valid word c t.r _ (vB t.r (by simp)) wr (T.dim_strand _)
      obtain ⟨α,ch⟩ := T.colour_of_valid word c h _ (vB h (by simp)) wh T.dim_host
      obtain ⟨β,cb⟩ := T.colour_of_valid word c b _ (vB b (by simp)) wb T.dim_host
      have vIn : Valid T.alphabet.dim (word yIn) (c yIn) := vB yIn (by simp)
      have vOut : Valid T.alphabet.dim (word yIn) (c yOut) := by rw [wIn,← wOut]; exact vB yOut (by simp)
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,SegTerm.names] at nd
      have nd8 : [b,yOut,h,yIn,start,t.r,t.ℓ,t.out].Nodup := nd.sublist (by
        refine .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ ?_)))))))))
        exact List.Sublist.refl _)
      have d := nd
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at d
      obtain ⟨⟨-,-,-,-,-,-,-,nbo,-,-⟩,⟨-,-,-,-,-,-,noo,-,-⟩,⟨-,-,-,-,-,nho,-,-⟩,⟨-,-,-,-,nio,-,-⟩,-,
        ⟨-,-,nro,-,-⟩,⟨-,nℓo,-,-⟩,-⟩ := d
      have e := T.strip_hostPass_region' t.shore ws word t.r t.ℓ h b start t.out yIn yOut nd8 wr wℓ wh wb wst wo
        (by rw [wIn,wOut]) (by rw [wIn]; exact old) (by rw [wIn]; exact based) c vIn vOut ρ α β cr ch cb
      have fin : segFinish start [t] = t.out := by simp [segFinish]
      rw [fin]
      simp only [List.map_cons,List.map_nil,segCorners,unfoldInner,unfoldNodes,SegTerm.xOut]
      rw [regionValue_perm_nodes T.alphabet ws word _ (List.Perm.swap _ _ []) c,← e]
      have j := junction_region T.alphabet ws word [yOut] [t.ℓ] [cornerNode (T.L.corner t.shore) t.ℓ h b]
        (T.strip t.shore) t.r yIn t.yo yOut t.ℓ e₀ aW W empty hW wyo wOut (Or.inl (by simp)) (List.nodup_singleton _)
        ⟨Ne.symm nro,Ne.symm nio,Ne.symm nℓo,Ne.symm noo⟩
        (fun v hv => by
          rw [List.mem_singleton.mp hv]
          simp [cornerNode,Ne.symm nℓo,Ne.symm nho,Ne.symm nbo])
        c (fun e he => by rw [List.mem_singleton.mp he]; exact vB yOut (by simp))
      simp only [List.singleton_append,List.cons_append,List.nil_append] at j
      calc regionValue T.alphabet ws word [t.ℓ] [stripNode (T.strip t.shore) t.r yIn yOut t.ℓ,
            cornerNode (T.L.corner t.shore) t.ℓ h b] c
          = regionValue T.alphabet ws word [t.ℓ] [cornerNode (T.L.corner t.shore) t.ℓ h b,
              stripNode (T.strip t.shore) t.r yIn yOut t.ℓ] c :=
            regionValue_perm_nodes T.alphabet ws word _ (List.Perm.swap _ _ []) c
        _ = _ := j.symm
        _ = _ := regionValue_perm_nodes T.alphabet ws word _ (List.perm_append_comm (l₁ := [_]) (l₂ := [_,_])) c
  | t :: t' :: ts, h, start, b, yIn, yOut, c, _, nd, wt, wtXY, wh, wb, wst, wIn, wOut, vB => by
      have ih := unfold_segment ws word W e₀ aW empty hW old based (t' :: ts)
      obtain ⟨wr,wℓ,wo,wyo⟩ := wt t List.mem_cons_self
      obtain ⟨wx,wy⟩ := wtXY t (by simp)
      have wt' : ∀ u ∈ t' :: ts, word u.r = [(T.L.strand u.shore,false)] ∧ word u.ℓ = [(T.L.strand u.shore,false)] ∧
          word u.out = [(T.L.host,false)] ∧ word u.yo = W :=
        fun u hu => wt u (List.mem_cons_of_mem _ hu)
      have wtXY' : ∀ u ∈ (t' :: ts).dropLast, word u.x = [(T.L.host,false)] ∧ word u.y = W :=
        fun u hu => wtXY u (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hu)
      have fin : segFinish start (t :: t' :: ts) = segFinish t.out (t' :: ts) := segFinish_cons_cons start t t' ts
      have finOut : segFinish t.out (t' :: ts) ∈ (t' :: ts).map SegTerm.out :=
        segFinish_mem t.out (t' :: ts) (List.cons_ne_nil _ _)
      have wfin : word (segFinish t.out (t' :: ts)) = [(T.L.host,false)] := by
        obtain ⟨u,hu,eu⟩ := List.mem_map.mp finOut
        rw [← eu]; exact (wt' u hu).2.2.1
      have master : ([b,yOut,h,yIn,start,t.r,t.ℓ,t.x,t.yo,t.y,t.out] ++ (t' :: ts).flatMap SegTerm.names).Nodup := by
        simpa only [List.flatMap_cons,SegTerm.names,List.cons_append,List.nil_append] using nd
      obtain ⟨ndHead,ndRest,apart⟩ := List.nodup_append.mp master
      have fresh : ∀ e ∈ [b,yOut,h,yIn,start,t.r,t.ℓ,t.x,t.yo,t.y,t.out], e ∉ (t' :: ts).flatMap SegTerm.names :=
        fun e he he' => apart e he e he' rfl
      have lastApart : ∀ e ∈ [b,yOut,h,yIn,start,t.r,t.ℓ,t.x,t.yo,t.y], e ≠ t.out := fun e he =>
        (List.nodup_append.mp (show ([b,yOut,h,yIn,start,t.r,t.ℓ,t.x,t.yo,t.y] ++ [t.out]).Nodup from ndHead)).2.2
          e he t.out (List.mem_singleton_self _)
      have outsRest : ∀ e ∈ (t' :: ts).map SegTerm.out, e ∈ (t' :: ts).flatMap SegTerm.names :=
        fun e he => (outs_sublist _).subset he
      have rsRest : ∀ e ∈ (t' :: ts).map SegTerm.r, e ∈ (t' :: ts).flatMap SegTerm.names :=
        fun e he => (rs_sublist _).subset he
      have I₁nd : (t.out :: (t' :: ts).map SegTerm.out).Nodup :=
        List.nodup_cons.mpr ⟨fun hm => fresh t.out (by simp) (outsRest _ hm),ndRest.sublist (outs_sublist _)⟩
      have startNd : (start :: t.out :: (t' :: ts).map SegTerm.out).Nodup :=
        List.nodup_cons.mpr ⟨fun hm => by
          rcases List.mem_cons.mp hm with hm | hm
          · exact lastApart start (by simp) hm
          · exact fresh start (by simp) (outsRest _ hm),I₁nd⟩
      have newNd : [t.ℓ,t.x,t.yo,t.y].Nodup := ndHead.sublist (by
        refine .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ ?_)))))))))
        exact List.nil_sublist _)
      have stepNd : [b,yOut,h,yIn,start,t.r,t.ℓ,t.x,t.yo,t.y,t.out,segFinish t.out (t' :: ts)].Nodup :=
        master.sublist ((List.Sublist.refl [b,yOut,h,yIn,start,t.r,t.ℓ,t.x,t.yo,t.y,t.out]).append
          (List.singleton_sublist.mpr
          ((outs_sublist _).subset finOut)))
      have ihNd : (b :: yOut :: t.x :: t.y :: t.out :: (t' :: ts).flatMap SegTerm.names).Nodup := master.sublist (by
        refine .cons_cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _
          (.cons_cons _ ?_))))))))))
        exact List.Sublist.refl _)
      have inHead : ∀ e, e ∈ [b,yOut,h,yIn,start,t.r,t.ℓ,t.x,t.yo,t.y] →
          e ∉ t.out :: (t' :: ts).map SegTerm.out ∧ e ∉ unfoldInner ((t' :: ts).map SegTerm.xOut) := fun e he =>
        ⟨fun hm => by
          rcases List.mem_cons.mp hm with hm | hm
          · exact lastApart e he hm
          · exact fresh e (List.mem_append_left _ he) (outsRest _ hm),
         fun hm => fresh e (List.mem_append_left _ he) (names_xOut_sub _ e (unfoldInner_sub _ e hm))⟩
      have restFix : ∀ e ∈ (t' :: ts).flatMap SegTerm.names, Equiv.swap t.x t.out e = e := fun e he =>
        Equiv.swap_apply_of_ne_of_ne (fun h' => fresh t.x (by simp) (h' ▸ he))
          (fun h' => fresh t.out (by simp) (h' ▸ he))
      have xApart : ∀ e, e ∈ [b,yOut,h,yIn,start,t.r,t.ℓ] ∨ e ∈ [t.yo,t.y,t.out] → e ≠ t.x := fun e he =>
        ne_of_nodup_mid (l₁ := [b,yOut,h,yIn,start,t.r,t.ℓ]) (l₂ := [t.yo,t.y,t.out]) ndHead he
      have headFix : ∀ e ∈ [b,yOut,h,yIn,start,t.r,t.ℓ,t.yo,t.y], Equiv.swap t.x t.out e = e := by
        intro e he
        have ho : e ≠ t.out := lastApart e (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he ⊢
          rcases he with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h'])
        have hx : e ≠ t.x := xApart e (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he ⊢
          rcases he with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h'])
        exact Equiv.swap_apply_of_ne_of_ne hx ho
      rw [fin]
      calc regionValue T.alphabet ws word (start :: t.out :: (t' :: ts).map SegTerm.out)
            (hostPassNode T.hostPass ⟨h,start,segFinish t.out (t' :: ts),b,yIn,yOut⟩ ::
              cornerNode (T.L.corner t.shore) t.r start t.out :: segCorners T.L t.out (t' :: ts)) c
          = regionValue T.alphabet ws word ((t.out :: (t' :: ts).map SegTerm.out) ++ [start])
              (segCorners T.L t.out (t' :: ts) ++ [hostPassNode T.hostPass ⟨h,start,segFinish t.out (t' :: ts),b,yIn,yOut⟩,
                cornerNode (T.L.corner t.shore) t.r start t.out]) c := by
            rw [regionValue_perm_internal T.alphabet ws word _ (List.perm_append_singleton start _).symm startNd c]
            exact regionValue_perm_nodes T.alphabet ws word _ (List.perm_append_comm (l₁ := [_,_])) c
        _ = regionValue T.alphabet ws word ((t.out :: (t' :: ts).map SegTerm.out) ++ [t.ℓ,t.x,t.yo,t.y])
              (segCorners T.L t.out (t' :: ts) ++ [stripNode (T.strip t.shore) t.r yIn t.yo t.ℓ,
                bundleNode e₀ aW t.yo [(t.y,false)],cornerNode (T.L.corner t.shore) t.ℓ h t.x,
                hostPassNode T.hostPass ⟨t.x,t.out,segFinish t.out (t' :: ts),b,t.y,yOut⟩]) c := by
            have e := regionValue_replace T.alphabet ws word (h :: b :: yIn :: yOut :: (t :: t' :: ts).map SegTerm.r)
              (t.out :: (t' :: ts).map SegTerm.out) [start] [t.ℓ,t.x,t.yo,t.y] (segCorners T.L t.out (t' :: ts))
              [hostPassNode T.hostPass ⟨h,start,segFinish t.out (t' :: ts),b,yIn,yOut⟩,
                cornerNode (T.L.corner t.shore) t.r start t.out]
              [stripNode (T.strip t.shore) t.r yIn t.yo t.ℓ,bundleNode e₀ aW t.yo [(t.y,false)],
                cornerNode (T.L.corner t.shore) t.ℓ h t.x,
                hostPassNode T.hostPass ⟨t.x,t.out,segFinish t.out (t' :: ts),b,t.y,yOut⟩] 1 I₁nd
              (fun v hv e he hp => by
                obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
                have eH : p.1 ∈ [b,yOut,h,yIn,start,t.r,t.ℓ,t.x,t.yo,t.y] := by
                  rcases he with he | he
                  · rw [List.mem_singleton.mp he]; simp
                  · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
                    rcases he with he | he | he | he <;> rw [he] <;> simp
                rcases segCorners_ports T.L t.out (t' :: ts) v hv p hp' with h₁ | h₁
                · exact lastApart _ eH h₁
                · exact fresh _ (List.mem_append_left _ eH) h₁)
              (fun c' v' => by
                rw [one_mul]
                obtain ⟨ρ,cr⟩ := T.colour_of_valid word c' t.r _ (v' t.r (Or.inl (by simp))) wr (T.dim_strand _)
                obtain ⟨α,ch⟩ := T.colour_of_valid word c' h _ (v' h (Or.inl (by simp))) wh T.dim_host
                obtain ⟨μ,cm⟩ := T.colour_of_valid word c' t.out _ (v' t.out (Or.inr (by simp))) wo T.dim_host
                obtain ⟨β',cb'⟩ := T.colour_of_valid word c' _ _ (v' _ (Or.inr (List.mem_cons_of_mem _ finOut))) wfin
                  T.dim_host
                obtain ⟨β,cb⟩ := T.colour_of_valid word c' b _ (v' b (Or.inl (by simp))) wb T.dim_host
                have vIn : Valid T.alphabet.dim W (c' yIn) := wIn ▸ v' yIn (Or.inl (by simp))
                have vOut : Valid T.alphabet.dim W (c' yOut) := wOut ▸ v' yOut (Or.inl (by simp))
                exact T.unfold_stepJ t.shore ws word W e₀ aW empty hW t.r t.ℓ h start t.out _ b t.x yIn t.yo t.y yOut
                  stepNd wr wℓ wh wst wo wfin wb wx wIn wOut wyo wy old based c' vIn vOut ρ α μ β' β cr ch cm cb' cb)
              c vB
            rw [one_mul] at e
            exact e
        _ = regionValue T.alphabet ws word ([t.ℓ,t.x,t.yo,t.y] ++ (t.out :: (t' :: ts).map SegTerm.out))
              ([stripNode (T.strip t.shore) t.r yIn t.yo t.ℓ,bundleNode e₀ aW t.yo [(t.y,false)],
                cornerNode (T.L.corner t.shore) t.ℓ h t.x] ++
                (hostPassNode T.hostPass ⟨t.x,t.out,segFinish t.out (t' :: ts),b,t.y,yOut⟩ ::
                  segCorners T.L t.out (t' :: ts))) c := by
            rw [regionValue_perm_internal T.alphabet ws word _ List.perm_append_comm
              (List.nodup_append.mpr ⟨I₁nd,newNd,fun a ha b' hb' e => by
                subst e
                exact (inHead a (by
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb' ⊢
                  rcases hb' with hb' | hb' | hb' | hb' <;> simp [hb'])).1 ha⟩) c]
            exact regionValue_perm_nodes T.alphabet ws word _ List.perm_append_comm c
        _ = regionValue T.alphabet ws word ([t.ℓ,t.x,t.yo,t.y] ++ unfoldInner ((t' :: ts).map SegTerm.xOut))
              ([stripNode (T.strip t.shore) t.r yIn t.yo t.ℓ,bundleNode e₀ aW t.yo [(t.y,false)],
                cornerNode (T.L.corner t.shore) t.ℓ h t.x] ++
                T.unfoldNodes e₀ aW t.x t.y b yOut ((t' :: ts).map SegTerm.xOut)) c := by
            have e := regionValue_replace T.alphabet ws word (h :: b :: yIn :: yOut :: (t :: t' :: ts).map SegTerm.r)
              [t.ℓ,t.x,t.yo,t.y] (t.out :: (t' :: ts).map SegTerm.out) (unfoldInner ((t' :: ts).map SegTerm.xOut))
              [stripNode (T.strip t.shore) t.r yIn t.yo t.ℓ,bundleNode e₀ aW t.yo [(t.y,false)],
                cornerNode (T.L.corner t.shore) t.ℓ h t.x]
              (hostPassNode T.hostPass ⟨t.x,t.out,segFinish t.out (t' :: ts),b,t.y,yOut⟩ ::
                segCorners T.L t.out (t' :: ts)) (T.unfoldNodes e₀ aW t.x t.y b yOut ((t' :: ts).map SegTerm.xOut))
              1 newNd
              (fun v hv e he hp => by
                obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
                have pH : p.1 ∈ [b,yOut,h,yIn,start,t.r,t.ℓ,t.x,t.yo,t.y] := by
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp'
                    rcases hp' with rfl | rfl | rfl | rfl <;> simp
                  · simp only [bundleNode,List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,
                      List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp'
                    rcases hp' with rfl | rfl <;> simp
                  · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp'
                    rcases hp' with rfl | rfl | rfl <;> simp
                rcases he with he | he
                · exact (inHead _ pH).1 he
                · exact (inHead _ pH).2 he)
              (fun c' v' => by
                rw [one_mul]
                exact ih t.x t.out b t.y yOut c' (List.cons_ne_nil _ _) ihNd wt' wtXY' wx wb wo wy wOut (fun e he => by
                  simp only [List.mem_cons] at he
                  rcases he with rfl | rfl | rfl | rfl | he
                  · exact v' _ (Or.inr (by simp))
                  · exact v' _ (Or.inl (by simp))
                  · exact v' _ (Or.inr (by simp))
                  · exact v' _ (Or.inl (by simp))
                  · exact v' _ (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))))))))
              c vB
            rw [one_mul] at e
            exact e
        _ = regionValue T.alphabet ws word ([t.ℓ,t.out,t.yo,t.y] ++ unfoldInner ((t' :: ts).map SegTerm.xOut))
              ([stripNode (T.strip t.shore) t.r yIn t.yo t.ℓ,bundleNode e₀ aW t.yo [(t.y,false)],
                cornerNode (T.L.corner t.shore) t.ℓ h t.out] ++
                T.unfoldNodes e₀ aW t.out t.y b yOut ((t' :: ts).map SegTerm.xOut)) c := by
            -- the corner writes its own host ribbon again: rename `t.x` and `t.out`, neither a boundary ribbon
            have restXOut : ∀ e ∈ ((t' :: ts).map SegTerm.xOut).flatMap SegTerm.names, Equiv.swap t.x t.out e = e :=
              fun e he => restFix e (names_xOut_sub _ e he)
            refine (regionValue_alpha T.alphabet ws word word _ _ (Equiv.swap t.x t.out)
              (fun e => Equiv.swap_apply_self _ _ _) (fun e _ => ?_) (fun e he heI => ?_) c).trans ?_
            · by_cases e1 : e = t.x
              · rw [e1,Equiv.swap_apply_left,wo,wx]
              · by_cases e2 : e = t.out
                · rw [e2,Equiv.swap_apply_right,wx,wo]
                · rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
            · by_cases e1 : e = t.x
              · exact absurd (List.mem_append_left _ (by simp [e1])) heI
              · by_cases e2 : e = t.out
                · exfalso
                  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp he
                  obtain ⟨p,hp',hpe⟩ := List.mem_map.mp hp
                  rcases List.mem_append.mp hv with hv | hv
                  · have pH : p.1 ∈ [b,yOut,h,yIn,start,t.r,t.ℓ,t.x,t.yo,t.y] := by
                      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp'
                        rcases hp' with rfl | rfl | rfl | rfl <;> simp
                      · simp only [bundleNode,List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,
                          List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp'
                        rcases hp' with rfl | rfl <;> simp
                      · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp'
                        rcases hp' with rfl | rfl | rfl <;> simp
                    exact lastApart _ pH (hpe.trans e2)
                  · rcases T.unfoldNodes_ports e₀ aW t.x t.y b yOut _ v hv p hp' with h₁ | h₁ | h₁ | h₁ | h₁
                    · exact lastApart t.x (by simp) (h₁.symm.trans (hpe.trans e2))
                    · exact lastApart t.y (by simp) (h₁.symm.trans (hpe.trans e2))
                    · exact lastApart b (by simp) (h₁.symm.trans (hpe.trans e2))
                    · exact lastApart yOut (by simp) (h₁.symm.trans (hpe.trans e2))
                    · exact fresh t.out (by simp) (hpe.trans e2 ▸ names_xOut_sub _ _ h₁)
                · exact Equiv.swap_apply_of_ne_of_ne e1 e2
            · have hx : Equiv.swap t.x t.out t.x = t.out := Equiv.swap_apply_left _ _
              have fix := headFix
              simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at fix
              obtain ⟨fb,fyOut,fh,fyIn,-,fr,fℓ,fyo,fy⟩ := fix
              have restOwn : ∀ u ∈ (t' :: ts).map SegTerm.xOut, ∀ e ∈ u.names, Equiv.swap t.x t.out e = e :=
                fun u hu e he => restXOut e (List.mem_flatMap.mpr ⟨u,hu,he⟩)
              have fixR : ∀ u ∈ (t' :: ts).map SegTerm.xOut, Equiv.swap t.x t.out u.r = u.r ∧
                  Equiv.swap t.x t.out u.ℓ = u.ℓ ∧ Equiv.swap t.x t.out u.yo = u.yo := fun u hu =>
                ⟨restOwn u hu _ (by simp [SegTerm.names]),restOwn u hu _ (by simp [SegTerm.names]),
                  restOwn u hu _ (by simp [SegTerm.names])⟩
              have fixXY : ∀ u ∈ ((t' :: ts).map SegTerm.xOut).dropLast, Equiv.swap t.x t.out u.x = u.x ∧
                  Equiv.swap t.x t.out u.y = u.y := fun u hu =>
                ⟨restOwn u (List.mem_of_mem_dropLast hu) _ (by simp [SegTerm.names]),
                  restOwn u (List.mem_of_mem_dropLast hu) _ (by simp [SegTerm.names])⟩
              congr 1
              · rw [List.map_append,unfoldInner_rename_fix _ _ (fun u hu => ⟨(fixR u hu).2.1,(fixR u hu).2.2⟩) fixXY]
                simp [hx,fℓ,fyo,fy]
              · rw [List.map_append,T.unfoldNodes_rename_fix e₀ aW _ _ _ _ _ _ fixR fixXY,hx,fy,fb,fyOut]
                simp [renameNode,stripNode,bundleNode,cornerNode,hx,fr,fyIn,fℓ,fyo,fy,fh]
        _ = _ := rfl

end ReplayTable

end SymPlGH.Record.Direct
