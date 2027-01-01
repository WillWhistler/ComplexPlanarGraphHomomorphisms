module

public import SymPlGH.Even.Direct.HostPassageRegion
public import SymPlGH.Even.Direct.White.WhiteBigonChordMap
public import SymPlGH.Even.Direct.Widget

/-!
# The white bigon with its interior as one map, on the drawing

Theorem 14.10 (identity (WB) and the splice). After the clearing of Theorem 14.10
the four corners of a white bigon are bare except for one strip on the stem of each deleted corner: the strip of `A_L`
on the stem of the deleted `P` (corner `(lx₁; a → h₁)`) carries the old output word `U` of the interior from the
ribbon `u` out to the ribbon `e₁`, and the strip of `A_R` on the stem of the deleted `Q` (corner `(ly₂; c → h₂)`)
carries the old input word `W` from the ribbon `e₃` in to the ribbon `w`. The interior is an old region `O : W → U`
from `w` to `u`, natural for the passage of `A_L`. The surviving corners are `Q (ly₁; h₁ → b)` and `P (lx₂; h₂ → d)`;
their legs are legs of the COPY nodes of `x` and `y`.

The splice (Theorem 14.10) writes the merged face: the surviving `Q (ly₁; c' → b)`, and one host passage of `W` from `a`
over the segment that starts at the surviving `P (lx₂; a' → d)` and comes back at `c`, on to `c'`; its `Y` ribbons
are `w` (read by `O`) and `e₃`. `O` now writes `e₁` in place of `u`. The COPY nodes of `x` and `y` lose the roots of
the two deleted stems.

(WB) holds for all host matrices `X`, `Y`; at the matrix units `X = E_{βα}`, `Y = E_{δγ}` of the colours `α, β, γ, δ`
of the host ribbons `a, b, c, d` both traces are entries of products of the bigon corners. So the identity is a region
identity cut open at `a, b, c, d`: `ReplayTable.chord_region`, the old region is `q⁻¹` times the new one at every
colouring of the ribbons outside the two regions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The ribbons of a white bigon read as one chord (Theorem 14.10). -/
structure ChordNames where
  /-- The roots of the stems of the deleted corners at `x` and at `y`. -/
  rx : ℕ
  ry : ℕ
  /-- The corner legs of the deleted `P` and of the deleted `Q`. -/
  lx₁ : ℕ
  ly₂ : ℕ
  /-- The legs of the surviving `P` and of the surviving `Q` (bare stems). -/
  lx₂ : ℕ
  ly₁ : ℕ
  /-- The host ribbon into the deleted `P`, the ribbon between the two corners of `F₁`, the ribbon out of the
  surviving `Q`. -/
  a : ℕ
  h₁ : ℕ
  b : ℕ
  /-- The host ribbon into the deleted `Q`, the ribbon between the two corners of `F₂`, the ribbon out of the
  surviving `P`. -/
  c : ℕ
  h₂ : ℕ
  d : ℕ
  /-- The outer and inner `Y` ribbons of the strip of `x` (word `U`). -/
  e₁ : ℕ
  u : ℕ
  /-- The inner and outer `Y` ribbons of the strip of `y` (word `W`). -/
  w : ℕ
  e₃ : ℕ
  /-- The two new host ribbons of the merged face. -/
  a' : ℕ
  c' : ℕ

namespace ChordNames

variable (n : ChordNames)

/-- The host passage of the merged face (Theorem 14.10): from `a` over the segment starting at `a'`
and ending at `c`, on
to `c'`, with the `Y` ribbons `w` (read by the interior) and `e₃`. -/
def passage : HostPassage := ⟨n.a,n.a',n.c,n.c',n.w,n.e₃⟩

/-- The ribbons summed at the colours of the chord: the `Y` ribbon `w`, the legs of the two deleted corners and the
`Y` ribbon `u`, then the roots of the two deleted stems. -/
def colourSums : List ℕ := [n.w,n.lx₁,n.ly₂,n.u,n.rx,n.ry]

/-- The ribbons summed in the old region: the colours of the chord, the interior, the host ribbons between the corners
of the two black faces. -/
def oldInner (IO : List ℕ) : List ℕ := n.colourSums ++ IO ++ [n.h₁,n.h₂]

/-- The ribbons summed in the new region: the input `w` of the interior, the interior, the two new host ribbons. -/
def newInner (IO : List ℕ) : List ℕ := [n.w] ++ IO ++ [n.a',n.c']

end ChordNames

/-- A permutation of a list with all entries equal has all entries equal. -/
theorem allEqual_of_perm {l l' : List ℕ} (p : l.Perm l') (h : AllEqual l) : AllEqual l' :=
  fun a ha b hb => h a (p.symm.subset ha) b (p.symm.subset hb)

/-- **A leg of a COPY node summed against a function of its colour** (Theorem 14.10: the root of a deleted stem leaves
the COPY node of its vertex): the sum is the COPY node on the other legs, the function read at the colour of another
leg `ℓ`. -/
theorem copy_leg_sum {K : Type} [CommRing K] {n : ℕ} (L : List ℕ) (nd : L.Nodup) (r ℓ : ℕ) (hr : r ∈ L)
    (hℓ : ℓ ∈ L) (hne : r ≠ ℓ) (c : ℕ → List ℕ) (x : ℕ) (hx : x < n) (cℓ : c ℓ = [x]) (f : ℕ → K) :
    ∑ t : Fin n, (if AllEqual (L.flatMap (Function.update c r [t.val])) then (1 : K) else 0) * f t.val =
      (if AllEqual ((L.erase r).flatMap c) then 1 else 0) * f x := by
  have rOut : r ∉ L.erase r := nd.not_mem_erase
  have ℓIn : ℓ ∈ L.erase r := (List.mem_erase_of_ne (Ne.symm hne)).mpr hℓ
  have split : ∀ t : ℕ, (L.flatMap (Function.update c r [t])).Perm (t :: (L.erase r).flatMap c) := by
    intro t
    have p := ((List.perm_cons_erase hr).flatMap_right (fun e => Function.update c r [t] e))
    refine p.trans ?_
    simp only [List.flatMap_cons,Function.update_self,List.singleton_append]
    refine List.Perm.cons _ (List.Perm.of_eq (List.flatMap_congr fun e he => ?_))
    exact Function.update_of_ne (fun h : e = r => rOut (h ▸ he)) _ _
  have xIn : x ∈ (L.erase r).flatMap c := List.mem_flatMap.mpr ⟨ℓ,ℓIn,by simp [cℓ]⟩
  have iff : ∀ t : ℕ, AllEqual (L.flatMap (Function.update c r [t])) ↔ t = x ∧ AllEqual ((L.erase r).flatMap c) := by
    intro t
    constructor
    · intro h
      have h' := allEqual_of_perm (split t) h
      refine ⟨h' t List.mem_cons_self x (List.mem_cons_of_mem _ xIn),fun a ha b hb =>
        h' a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    · rintro ⟨rfl,h⟩
      refine allEqual_of_perm (split t).symm fun a ha b hb => ?_
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact h _ xIn _ hb
      · exact h _ ha _ xIn
      · exact h _ ha _ hb
  rw [Fintype.sum_eq_single ⟨x,hx⟩ fun t ht => by
    rw [ite_eq_right fun h => ht (Fin.ext ((iff t.val).mp h).1),zero_mul]]
  simp only [iff,true_and]

/-- The trace of a matrix times a matrix unit is an entry. -/
theorem trace_mul_single {K : Type} [CommRing K] {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    Matrix.trace (M * Matrix.single i j 1) = M j i := by
  rw [Matrix.trace_mul_single]
  simp

/-- The trace of `Q X N` at the matrix unit `X = E_{βα}` is `Σ_i Q_{iβ} N_{αi}`. -/
theorem trace_mul_single_mul {K : Type} [CommRing K] {m : ℕ} (Q N : Matrix (Fin m) (Fin m) K) (β α : Fin m) :
    Matrix.trace (Q * Matrix.single β α 1 * N) = ∑ i : Fin m, Q i β * N α i := by
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,trace_mul_single,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A sum over a strand ribbon first is a sum over the `q` colours of the strand. -/
theorem sumCol_strand_cons (word : ℕ → Word) (s : Bool) (e : ℕ) (we : word e = [(T.L.strand s,false)])
    (es : List ℕ) (f : (ℕ → List ℕ) → K) (c : ℕ → List ℕ) :
    sumCol T.alphabet.dim word (e :: es) f c =
      ∑ j : Fin T.q, sumCol T.alphabet.dim word es f (Function.update c e [j.val]) := by
  rw [sumCol_cons_single T.alphabet.dim word e (T.L.strand s) we]
  exact Fintype.sum_equiv (finCongr (T.dim_strand s)) _ _ fun j => rfl

/-- A sum over a host ribbon first is a sum over the `q` colours of the host. -/
theorem sumCol_host_cons (word : ℕ → Word) (e : ℕ) (we : word e = [(T.L.host,false)]) (es : List ℕ)
    (f : (ℕ → List ℕ) → K) (c : ℕ → List ℕ) :
    sumCol T.alphabet.dim word (e :: es) f c =
      ∑ j : Fin T.q, sumCol T.alphabet.dim word es f (Function.update c e [j.val]) := by
  rw [sumCol_cons_single T.alphabet.dim word e T.L.host we]
  exact Fintype.sum_equiv (finCongr T.dim_host) _ _ fun j => rfl

/-- The tensor of a corner at the colours of its three ports is an entry of its corner matrix. -/
theorem corner_at (ws : WordProgram) (word : ℕ → Word) (s : Bool) (c : ℕ → List ℕ) (leg hin hout t : ℕ)
    (i j : Fin T.q) (cl : c leg = [t]) (ci : c hin = [i.val]) (co : c hout = [j.val]) :
    vertexTensor T.alphabet ws word c (cornerNode (T.L.corner s) leg hin hout) = T.cornerMat s t i j := by
  rw [T.vertexTensor_corner s ws word c leg hin hout,cl,ci,co]
  cases s <;> rfl

/-- The COPY nodes of the two vertices and the strips on the stems of the two deleted corners (Theorem 14.10). -/
def chordFrame (legsX legsY : List ℕ) (n : ChordNames) : List MacroVertex :=
  [copyNode T.L legsX,copyNode T.L legsY,stripNode (T.strip false) n.rx n.e₁ n.u n.lx₁,
    stripNode (T.strip true) n.ly₂ n.w n.e₃ n.ry]

/-- The four corners of the bigon (Theorem 14.10): the deleted `P` and the surviving `Q` of `F₁`,
the deleted `Q` and the
surviving `P` of `F₂`. -/
def chordCorners (n : ChordNames) : List MacroVertex :=
  [cornerNode (T.L.corner false) n.lx₁ n.a n.h₁,cornerNode (T.L.corner true) n.ly₁ n.h₁ n.b,
    cornerNode (T.L.corner true) n.ly₂ n.c n.h₂,cornerNode (T.L.corner false) n.lx₂ n.h₂ n.d]

/-- **The old region of the chord** (Theorem 14.10): the COPY nodes and the strips, the interior, the four corners. -/
def chordOld (legsX legsY : List ℕ) (Oold : List MacroVertex) (n : ChordNames) : List MacroVertex :=
  T.chordFrame legsX legsY n ++ Oold ++ T.chordCorners n

/-- The merged black face at the bigon (Theorem 14.10): the surviving `Q` reading `c'`, the host passage of `W`, the
surviving `P` reading `a'`. -/
def chordJoin (n : ChordNames) : List MacroVertex :=
  [cornerNode (T.L.corner true) n.ly₁ n.c' n.b,hostPassNode T.hostPass n.passage,
    cornerNode (T.L.corner false) n.lx₂ n.a' n.d]

/-- **The new region of the chord** (Theorem 14.10): the COPY nodes without the roots of the deleted stems, the interior
writing `e₁`, and the merged face. -/
def chordNew (legsX legsY : List ℕ) (Onew : List MacroVertex) (n : ChordNames) : List MacroVertex :=
  [copyNode T.L (legsX.erase n.rx),copyNode T.L (legsY.erase n.ry)] ++ Onew ++ T.chordJoin n

/-- **The four corners of the bigon** summed over the two host ribbons between them: the entries `(P_z Q_y)_{αβ}` and
`(Q_w P_x)_{γδ}` of the products of the corner matrices. -/
theorem chordCorners_value (ws : WordProgram) (word : ℕ → Word) (n : ChordNames) (c : ℕ → List ℕ)
    (h12 : n.h₁ ≠ n.h₂) (h1 : n.h₁ ∉ [n.lx₁,n.ly₁,n.ly₂,n.lx₂,n.a,n.b,n.c,n.d])
    (h2 : n.h₂ ∉ [n.lx₁,n.ly₁,n.ly₂,n.lx₂,n.a,n.b,n.c,n.d])
    (wh₁ : word n.h₁ = [(T.L.host,false)]) (wh₂ : word n.h₂ = [(T.L.host,false)])
    (z y w x : ℕ) (α β γ δ : Fin T.q) (cz : c n.lx₁ = [z]) (cy : c n.ly₁ = [y]) (cw : c n.ly₂ = [w])
    (cx : c n.lx₂ = [x]) (ca : c n.a = [α.val]) (cb : c n.b = [β.val]) (cc : c n.c = [γ.val])
    (cd : c n.d = [δ.val]) :
    sumCol T.alphabet.dim word [n.h₁,n.h₂] (fun c' => ((T.chordCorners n).map (vertexTensor T.alphabet ws word c')).prod)
        c =
      (T.cornerMat false z * T.cornerMat true y) α β * (T.cornerMat true w * T.cornerMat false x) γ δ := by
  simp only [List.mem_cons,List.not_mem_nil,not_or,or_false] at h1 h2
  obtain ⟨h1lx1,h1ly1,h1ly2,h1lx2,h1a,h1b,h1c,h1d⟩ := h1
  obtain ⟨h2lx1,h2ly1,h2ly2,h2lx2,h2a,h2b,h2c,h2d⟩ := h2
  rw [T.sumCol_host_cons word n.h₁ wh₁]
  simp only [T.sumCol_host_cons word n.h₂ wh₂]
  have each : ∀ i j : Fin T.q, sumCol T.alphabet.dim word [] (fun c' => ((T.chordCorners n).map
      (vertexTensor T.alphabet ws word c')).prod) (Function.update (Function.update c n.h₁ [i.val]) n.h₂ [j.val]) =
      (T.cornerMat false z α i * T.cornerMat true y i β) * (T.cornerMat true w γ j * T.cornerMat false x j δ) := by
    intro i j
    set c₂ := Function.update (Function.update c n.h₁ [i.val]) n.h₂ [j.val] with hc₂
    have k : ∀ e, e ≠ n.h₁ → e ≠ n.h₂ → c₂ e = c e := fun e e₁ e₂ => by
      rw [hc₂,Function.update_of_ne e₂,Function.update_of_ne e₁]
    have v₁ : c₂ n.h₁ = [i.val] := by rw [hc₂,Function.update_of_ne h12,Function.update_self]
    have v₂ : c₂ n.h₂ = [j.val] := by rw [hc₂,Function.update_self]
    have cz₂ : c₂ n.lx₁ = [z] := by rw [k _ (Ne.symm h1lx1) (Ne.symm h2lx1)]; exact cz
    have cy₂ : c₂ n.ly₁ = [y] := by rw [k _ (Ne.symm h1ly1) (Ne.symm h2ly1)]; exact cy
    have cw₂ : c₂ n.ly₂ = [w] := by rw [k _ (Ne.symm h1ly2) (Ne.symm h2ly2)]; exact cw
    have cx₂ : c₂ n.lx₂ = [x] := by rw [k _ (Ne.symm h1lx2) (Ne.symm h2lx2)]; exact cx
    have ca₂ : c₂ n.a = [α.val] := by rw [k _ (Ne.symm h1a) (Ne.symm h2a)]; exact ca
    have cb₂ : c₂ n.b = [β.val] := by rw [k _ (Ne.symm h1b) (Ne.symm h2b)]; exact cb
    have cc₂ : c₂ n.c = [γ.val] := by rw [k _ (Ne.symm h1c) (Ne.symm h2c)]; exact cc
    have cd₂ : c₂ n.d = [δ.val] := by rw [k _ (Ne.symm h1d) (Ne.symm h2d)]; exact cd
    simp only [sumCol,chordCorners,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [T.corner_at ws word false c₂ n.lx₁ n.a n.h₁ z α i cz₂ ca₂ v₁,
      T.corner_at ws word true c₂ n.ly₁ n.h₁ n.b y i β cy₂ v₁ cb₂,
      T.corner_at ws word true c₂ n.ly₂ n.c n.h₂ w γ j cw₂ cc₂ v₂,
      T.corner_at ws word false c₂ n.lx₂ n.h₂ n.d x j δ cx₂ v₂ cd₂]
    ring
  simp only [each]
  rw [← Finset.sum_mul_sum]
  simp only [Matrix.mul_apply]

/-- **The merged face at the bigon** summed over the two new host ribbons: `Tr(Q_y E_{βα} Γ^W_{rs}(P_x E_{δγ}))`. -/
theorem chordJoin_value (ws : WordProgram) (word : ℕ → Word) (n : ChordNames) (W : Word) (c : ℕ → List ℕ)
    (ac : n.a' ≠ n.c') (a1 : n.a' ∉ [n.ly₁,n.lx₂,n.a,n.b,n.c,n.d,n.w,n.e₃])
    (c1 : n.c' ∉ [n.ly₁,n.lx₂,n.a,n.b,n.c,n.d,n.w,n.e₃])
    (wa' : word n.a' = [(T.L.host,false)]) (wc' : word n.c' = [(T.L.host,false)])
    (wa : word n.a = [(T.L.host,false)]) (wcc : word n.c = [(T.L.host,false)])
    (ww : word n.w = W) (we₃ : word n.e₃ = W) (lw : (c n.w).length = W.length) (ls : (c n.e₃).length = W.length)
    (y x : Fin T.q) (α β γ δ : Fin T.q) (cy : c n.ly₁ = [y.val])
    (cx : c n.lx₂ = [x.val]) (ca : c n.a = [α.val]) (cb : c n.b = [β.val]) (cc : c n.c = [γ.val])
    (cd : c n.d = [δ.val]) :
    sumCol T.alphabet.dim word [n.a',n.c'] (fun c' => ((T.chordJoin n).map (vertexTensor T.alphabet ws word c')).prod) c =
      Matrix.trace (T.Qm y * Matrix.single β α 1 *
        T.hostBlock W (c n.w) (c n.e₃) (T.Pm x * Matrix.single δ γ 1)) := by
  simp only [List.mem_cons,List.not_mem_nil,not_or,or_false] at a1 c1
  obtain ⟨aly1,alx2,aa,ab,acc,ad,aw,ae3⟩ := a1
  obtain ⟨cly1,clx2,ca',cb',cc',cd',cw',ce3⟩ := c1
  rw [T.sumCol_host_cons word n.a' wa']
  simp only [T.sumCol_host_cons word n.c' wc']
  have each : ∀ i j : Fin T.q, sumCol T.alphabet.dim word [] (fun c' => ((T.chordJoin n).map
      (vertexTensor T.alphabet ws word c')).prod) (Function.update (Function.update c n.a' [i.val]) n.c' [j.val]) =
      T.Qm y j β * T.hostPassValue W (c n.w) (c n.e₃) i γ α j * T.Pm x i δ := by
    intro i j
    set c₂ := Function.update (Function.update c n.a' [i.val]) n.c' [j.val] with hc₂
    have k : ∀ e, e ≠ n.a' → e ≠ n.c' → c₂ e = c e := fun e e₁ e₂ => by
      rw [hc₂,Function.update_of_ne e₂,Function.update_of_ne e₁]
    have v₁ : c₂ n.a' = [i.val] := by rw [hc₂,Function.update_of_ne ac,Function.update_self]
    have v₂ : c₂ n.c' = [j.val] := by rw [hc₂,Function.update_self]
    have cy₂ : c₂ n.ly₁ = [y.val] := by rw [k _ (Ne.symm aly1) (Ne.symm cly1)]; exact cy
    have cx₂ : c₂ n.lx₂ = [x.val] := by rw [k _ (Ne.symm alx2) (Ne.symm clx2)]; exact cx
    have ca₂ : c₂ n.a = [α.val] := by rw [k _ (Ne.symm aa) (Ne.symm ca')]; exact ca
    have cb₂ : c₂ n.b = [β.val] := by rw [k _ (Ne.symm ab) (Ne.symm cb')]; exact cb
    have cc₂ : c₂ n.c = [γ.val] := by rw [k _ (Ne.symm acc) (Ne.symm cc')]; exact cc
    have cd₂ : c₂ n.d = [δ.val] := by rw [k _ (Ne.symm ad) (Ne.symm cd')]; exact cd
    have cw₂ : c₂ n.w = c n.w := k _ (Ne.symm aw) (Ne.symm cw')
    have ce₂ : c₂ n.e₃ = c n.e₃ := k _ (Ne.symm ae3) (Ne.symm ce3)
    have lw₂ : (c₂ n.w).length = W.length := by rw [cw₂]; exact lw
    have ls₂ : (c₂ n.e₃).length = W.length := by rw [ce₂]; exact ls
    simp only [sumCol,chordJoin,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [T.corner_at ws word true c₂ n.ly₁ n.c' n.b y.val j β cy₂ v₂ cb₂,
      T.corner_at ws word false c₂ n.lx₂ n.a' n.d x.val i δ cx₂ v₁ cd₂,
      T.vertexTensor_hostPass ws word c₂ n.passage W wa wa' wcc wc' ww we₃ α i γ j ca₂ v₁ cc₂ v₂ lw₂ ls₂]
    simp only [ChordNames.passage,cw₂,ce₂,T.cornerMat_true y,T.cornerMat_false x]
    ring
  simp only [each]
  rw [trace_mul_single_mul]
  have unit : T.Pm x * Matrix.single δ γ 1 = ∑ i : Fin T.q, T.Pm x i δ • Matrix.single i γ 1 := by
    ext p r
    simp [Matrix.mul_apply,Matrix.single_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_ite,ite_and,
      Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [unit,map_sum]
  simp only [map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,hostPassValue]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The interior and the corners of the old region at fixed colours of the chord** (Theorem 14.10): summed over the
interior and the two host ribbons between the corners, the old region is its frame, times the interior, times
`(P_z Q_y)_{αβ} (Q_w P_x)_{γδ}`. -/
theorem chord_old_inner (ws : WordProgram) (word : ℕ → Word) (n : ChordNames) (legsX legsY IO : List ℕ)
    (Oold : List MacroVertex) (c c₁ : ℕ → List ℕ) (ndOld : (n.oldInner IO).Nodup)
    (bnd : ∀ e ∈ [n.e₁,n.e₃,n.lx₂,n.ly₁,n.a,n.b,n.c,n.d], e ∉ n.oldInner IO)
    (xApart : ∀ e ∈ legsX, e ≠ n.rx → e ∉ n.oldInner IO) (yApart : ∀ e ∈ legsY, e ≠ n.ry → e ∉ n.oldInner IO)
    (oldAway : ∀ e ∈ portList Oold, e ∈ n.oldInner IO → e = n.u ∨ e = n.w ∨ e ∈ IO)
    (wh₁ : word n.h₁ = [(T.L.host,false)]) (wh₂ : word n.h₂ = [(T.L.host,false)])
    (z w x y : ℕ) (α β γ δ : Fin T.q) (cz : c₁ n.lx₁ = [z]) (cw : c₁ n.ly₂ = [w]) (cx : c n.lx₂ = [x])
    (cy : c n.ly₁ = [y]) (ca : c n.a = [α.val]) (cb : c n.b = [β.val]) (cc : c n.c = [γ.val])
    (cd : c n.d = [δ.val]) (out₁ : ∀ e ∉ n.colourSums, c₁ e = c e) :
    sumCol T.alphabet.dim word IO (fun c₂ => sumCol T.alphabet.dim word [n.h₁,n.h₂]
        (fun c₃ => ((T.chordOld legsX legsY Oold n).map (vertexTensor T.alphabet ws word c₃)).prod) c₂) c₁ =
      ((T.chordFrame legsX legsY n).map (vertexTensor T.alphabet ws word c₁)).prod *
        regionValue T.alphabet ws word IO Oold c₁ *
        ((T.cornerMat false z * T.cornerMat true y) α β * (T.cornerMat true w * T.cornerMat false x) γ δ) := by
  set Φ : K := (T.cornerMat false z * T.cornerMat true y) α β * (T.cornerMat true w * T.cornerMat false x) γ δ
    with hΦ
  have ndJIO : (n.colourSums ++ IO).Nodup := (List.nodup_append.mp ndOld).1
  have ndH : [n.h₁,n.h₂].Nodup := (List.nodup_append.mp ndOld).2.1
  have disH : ∀ a ∈ n.colourSums ++ IO, ∀ b ∈ [n.h₁,n.h₂], a ≠ b := (List.nodup_append.mp ndOld).2.2
  have ndIO : IO.Nodup := (List.nodup_append.mp ndJIO).2.1
  have disIO : ∀ a ∈ n.colourSums, ∀ b ∈ IO, a ≠ b := (List.nodup_append.mp ndJIO).2.2
  have memJ : ∀ e ∈ n.colourSums, e ∈ n.colourSums ++ IO := fun e he => List.mem_append_left _ he
  have memIO : ∀ e ∈ IO, e ∈ n.oldInner IO := fun e he => List.mem_append_left _ (List.mem_append_right _ he)
  have mem_h : ∀ e ∈ [n.h₁,n.h₂], e ∈ n.oldInner IO := fun e he => List.mem_append_right _ he
  have inJ : ∀ e, e = n.w ∨ e = n.lx₁ ∨ e = n.ly₂ ∨ e = n.u ∨ e = n.rx ∨ e = n.ry → e ∈ n.colourSums := by
    intro e he
    simp only [ChordNames.colourSums,List.mem_cons,List.not_mem_nil,or_false]
    exact he
  -- the frame reads the colour ribbons and ribbons outside the region
  have framePorts : ∀ v ∈ T.chordFrame legsX legsY n, ∀ p ∈ v.2,
      p.1 ∈ n.colourSums ∨ p.1 ∉ n.oldInner IO := by
    intro v hv p hp
    simp only [chordFrame,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp only [copyNode,List.mem_map] at hp
      obtain ⟨l,hl,rfl⟩ := hp
      by_cases e : l = n.rx
      · exact Or.inl (inJ _ (by simp [e]))
      · exact Or.inr (xApart l hl e)
    · simp only [copyNode,List.mem_map] at hp
      obtain ⟨l,hl,rfl⟩ := hp
      by_cases e : l = n.ry
      · exact Or.inl (inJ _ (by simp [e]))
      · exact Or.inr (yApart l hl e)
    · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact Or.inl (inJ _ (by simp))
      · exact Or.inr (bnd n.e₁ (by simp))
      · exact Or.inl (inJ _ (by simp))
      · exact Or.inl (inJ _ (by simp))
    · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact Or.inl (inJ _ (by simp))
      · exact Or.inl (inJ _ (by simp))
      · exact Or.inl (inJ _ (by simp))
      · exact Or.inr (bnd n.e₃ (by simp))
  have frameAway : ∀ (c' : ℕ → List ℕ) (e : ℕ) (l : List ℕ), e ∈ IO ++ [n.h₁,n.h₂] →
      ((T.chordFrame legsX legsY n).map (vertexTensor T.alphabet ws word (Function.update c' e l))).prod =
        ((T.chordFrame legsX legsY n).map (vertexTensor T.alphabet ws word c')).prod := by
    intro c' e l he
    refine prod_update T.alphabet ws word _ c' e l fun v hv hp => ?_
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    rcases framePorts v hv p hp' with h | h
    · rcases List.mem_append.mp he with h' | h'
      · exact disIO _ h _ h' rfl
      · exact disH _ (memJ _ h) _ h' rfl
    · rcases List.mem_append.mp he with h' | h'
      · exact h (memIO _ h')
      · exact h (mem_h _ h')
  have oNoH : ∀ v ∈ Oold, ∀ e ∈ [n.h₁,n.h₂], e ∉ v.2.map Prod.fst := by
    intro v hv e he hp
    rcases oldAway e (List.mem_flatMap.mpr ⟨v,hv,hp⟩) (mem_h e he) with rfl | rfl | h
    · exact disH _ (memJ _ (inJ _ (by simp))) _ he rfl
    · exact disH _ (memJ _ (inJ _ (by simp))) _ he rfl
    · exact disH _ (List.mem_append_right _ h) _ he rfl
  -- the two host ribbons between the corners avoid the other corner ribbons
  have hOut : ∀ e ∈ [n.lx₁,n.ly₁,n.ly₂,n.lx₂,n.a,n.b,n.c,n.d], ∀ h ∈ [n.h₁,n.h₂], h ≠ e := by
    intro e he h hh ehe
    subst ehe
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact disH _ (memJ _ (inJ _ (by simp))) _ hh rfl
    · exact bnd _ (by simp) (mem_h _ hh)
    · exact disH _ (memJ _ (inJ _ (by simp))) _ hh rfl
    · exact bnd _ (by simp) (mem_h _ hh)
    · exact bnd _ (by simp) (mem_h _ hh)
    · exact bnd _ (by simp) (mem_h _ hh)
    · exact bnd _ (by simp) (mem_h _ hh)
    · exact bnd _ (by simp) (mem_h _ hh)
  have h12 : n.h₁ ≠ n.h₂ := fun h => by
    have := List.nodup_cons.mp ndH
    exact this.1 (by simp [h])
  have lxIO : n.lx₁ ∉ IO := fun h => disIO _ (inJ _ (by simp)) _ h rfl
  have lyIO : n.ly₂ ∉ IO := fun h => disIO _ (inJ _ (by simp)) _ h rfl
  have bOut : ∀ e ∈ [n.e₁,n.e₃,n.lx₂,n.ly₁,n.a,n.b,n.c,n.d], e ∉ n.colourSums ++ IO := fun e he h =>
    bnd e he (List.mem_append_left _ h)
  -- the corners at an assignment that agrees with `c₁` outside the interior
  have step : ∀ c₂ : ℕ → List ℕ, (∀ e ∉ IO, c₂ e = c₁ e) →
      sumCol T.alphabet.dim word [n.h₁,n.h₂]
        (fun c₃ => ((T.chordOld legsX legsY Oold n).map (vertexTensor T.alphabet ws word c₃)).prod) c₂ =
      ((T.chordFrame legsX legsY n).map (vertexTensor T.alphabet ws word c₂)).prod *
        (Φ * (Oold.map (vertexTensor T.alphabet ws word c₂)).prod) := by
    intro c₂ out₂
    have keep : ∀ e, e ∉ n.colourSums ++ IO → c₂ e = c e := fun e he => by
      rw [out₂ e (fun h => he (List.mem_append_right _ h)),out₁ e (fun h => he (List.mem_append_left _ h))]
    simp only [chordOld,List.map_append,List.prod_append]
    rw [sumCol_mul_left T.alphabet.dim word [n.h₁,n.h₂]
      (fun c' => ((T.chordFrame legsX legsY n).map (vertexTensor T.alphabet ws word c')).prod *
        (Oold.map (vertexTensor T.alphabet ws word c')).prod)
      (fun c' => ((T.chordCorners n).map (vertexTensor T.alphabet ws word c')).prod)
      (fun c' e l he => by
        rw [frameAway c' e l (List.mem_append_right _ he),
          prod_update T.alphabet ws word Oold c' e l fun v hv => oNoH v hv e he]) c₂]
    rw [T.chordCorners_value ws word n c₂ h12 (fun h => hOut _ h _ (by simp) rfl) (fun h => hOut _ h _ (by simp) rfl)
      wh₁ wh₂ z y w x α β γ δ (by rw [out₂ _ lxIO]; exact cz) (by rw [keep _ (bOut _ (by simp))]; exact cy)
      (by rw [out₂ _ lyIO]; exact cw) (by rw [keep _ (bOut _ (by simp))]; exact cx)
      (by rw [keep _ (bOut _ (by simp))]; exact ca) (by rw [keep _ (bOut _ (by simp))]; exact cb)
      (by rw [keep _ (bOut _ (by simp))]; exact cc) (by rw [keep _ (bOut _ (by simp))]; exact cd),← hΦ]
    ring
  rw [sumCol_congr T.alphabet.dim word IO ndIO _ _ c₁ fun c₂ _ out₂ => step c₂ out₂,
    sumCol_mul_left T.alphabet.dim word IO
      (fun c' => ((T.chordFrame legsX legsY n).map (vertexTensor T.alphabet ws word c')).prod)
      (fun c' => Φ * (Oold.map (vertexTensor T.alphabet ws word c')).prod)
      (fun c' e l he => frameAway c' e l (List.mem_append_left _ he)) c₁,
    sumCol_const_mul]
  unfold regionValue
  ring

/-- **The roots of the deleted stems leave their COPY nodes** (Theorem 14.10): summed over the colours of the two roots,
the old region at the colours `z`, `w` of the deleted corner legs is the COPY nodes without the roots, the two strips
at the colours `x`, `y` of the vertices, the interior and the corner products. -/
theorem chord_old_roots (ws : WordProgram) (word : ℕ → Word) (n : ChordNames) (legsX legsY IO : List ℕ)
    (Oold : List MacroVertex) (U W : Word) (c c₁ : ℕ → List ℕ) (ndOld : (n.oldInner IO).Nodup)
    (bnd : ∀ e ∈ [n.e₁,n.e₃,n.lx₂,n.ly₁,n.a,n.b,n.c,n.d], e ∉ n.oldInner IO)
    (ndX : legsX.Nodup) (rxX : n.rx ∈ legsX) (lxX : n.lx₂ ∈ legsX)
    (ndY : legsY.Nodup) (ryY : n.ry ∈ legsY) (lyY : n.ly₁ ∈ legsY)
    (xApart : ∀ e ∈ legsX, e ≠ n.rx → e ∉ n.oldInner IO) (yApart : ∀ e ∈ legsY, e ≠ n.ry → e ∉ n.oldInner IO)
    (oldAway : ∀ e ∈ portList Oold, e ∈ n.oldInner IO → e = n.u ∨ e = n.w ∨ e ∈ IO)
    (wrx : word n.rx = [(T.L.strand false,false)]) (wlx₁ : word n.lx₁ = [(T.L.strand false,false)])
    (wry : word n.ry = [(T.L.strand true,false)]) (wly₂ : word n.ly₂ = [(T.L.strand true,false)])
    (wu : word n.u = U) (we₁ : word n.e₁ = U) (ww : word n.w = W) (we₃ : word n.e₃ = W)
    (wh₁ : word n.h₁ = [(T.L.host,false)]) (wh₂ : word n.h₂ = [(T.L.host,false)])
    (x y α β γ δ : Fin T.q) (cx : c n.lx₂ = [x.val]) (cy : c n.ly₁ = [y.val]) (ca : c n.a = [α.val])
    (cb : c n.b = [β.val]) (cc : c n.c = [γ.val]) (cd : c n.d = [δ.val])
    (vt : Valid T.alphabet.dim U (c n.e₁)) (vs : Valid T.alphabet.dim W (c n.e₃))
    (z w : ℕ) (cz : c₁ n.lx₁ = [z]) (cw : c₁ n.ly₂ = [w])
    (vu : Valid T.alphabet.dim U (c₁ n.u)) (vw : Valid T.alphabet.dim W (c₁ n.w))
    (out₁ : ∀ e ∉ n.colourSums, c₁ e = c e) :
    sumCol T.alphabet.dim word [n.rx,n.ry] (fun c₂ => sumCol T.alphabet.dim word IO (fun c₃ =>
        sumCol T.alphabet.dim word [n.h₁,n.h₂]
          (fun c₄ => ((T.chordOld legsX legsY Oold n).map (vertexTensor T.alphabet ws word c₄)).prod) c₃) c₂) c₁ =
      ((if AllEqual ((legsX.erase n.rx).flatMap c) then 1 else 0) *
          wordBlock T.q (T.pass false) U z x.val (c n.e₁) (c₁ n.u)) *
        ((if AllEqual ((legsY.erase n.ry).flatMap c) then 1 else 0) *
          wordBlock T.q (T.pass true) W y.val w (c₁ n.w) (c n.e₃)) *
        (regionValue T.alphabet ws word IO Oold (Function.update (Function.update c n.u (c₁ n.u)) n.w (c₁ n.w)) *
          ((T.cornerMat false z * T.cornerMat true y.val) α β * (T.cornerMat true w * T.cornerMat false x.val) γ δ)) := by
  have ndJ : n.colourSums.Nodup := (List.nodup_append.mp (List.nodup_append.mp ndOld).1).1
  have ndJ' := ndJ
  simp only [ChordNames.colourSums,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,
    List.nodup_nil,and_true,not_false_eq_true] at ndJ'
  obtain ⟨⟨w1,w2,w3,w4,w5⟩,⟨l1,l2,l3,l4⟩,⟨y1,y2,y3⟩,⟨u1,u2⟩,r1⟩ := ndJ'
  have memJ : ∀ e ∈ n.colourSums, e ∈ n.oldInner IO := fun e he =>
    List.mem_append_left _ (List.mem_append_left _ he)
  have notJ : ∀ e, e ∉ n.oldInner IO → e ∉ n.colourSums := fun e he h => he (memJ e h)
  have inJ : ∀ e, e = n.w ∨ e = n.lx₁ ∨ e = n.ly₂ ∨ e = n.u ∨ e = n.rx ∨ e = n.ry → e ∈ n.colourSums := by
    intro e he
    simp only [ChordNames.colourSums,List.mem_cons,List.not_mem_nil,or_false]
    exact he
  have e₁J : n.e₁ ∉ n.colourSums := notJ _ (bnd _ (by simp))
  have e₃J : n.e₃ ∉ n.colourSums := notJ _ (bnd _ (by simp))
  have hneX : n.rx ≠ n.lx₂ := fun h => bnd n.lx₂ (by simp) (by rw [← h]; exact memJ _ (inJ _ (by simp)))
  have hneY : n.ry ≠ n.ly₁ := fun h => bnd n.ly₁ (by simp) (by rw [← h]; exact memJ _ (inJ _ (by simp)))
  -- one term of the sum over the colours `t`, `t'` of the two roots
  have each : ∀ (t t' : Fin T.q) (c₂ : ℕ → List ℕ), c₂ n.rx = [t.val] → c₂ n.ry = [t'.val] →
      (∀ e, e ≠ n.rx → e ≠ n.ry → c₂ e = c₁ e) →
      sumCol T.alphabet.dim word IO (fun c₃ => sumCol T.alphabet.dim word [n.h₁,n.h₂]
          (fun c₄ => ((T.chordOld legsX legsY Oold n).map (vertexTensor T.alphabet ws word c₄)).prod) c₃) c₂ =
        ((if AllEqual (legsX.flatMap (Function.update c n.rx [t.val])) then 1 else 0) *
            wordBlock T.q (T.pass false) U z t.val (c n.e₁) (c₁ n.u)) *
          ((if AllEqual (legsY.flatMap (Function.update c n.ry [t'.val])) then 1 else 0) *
            wordBlock T.q (T.pass true) W t'.val w (c₁ n.w) (c n.e₃)) *
          (regionValue T.alphabet ws word IO Oold (Function.update (Function.update c n.u (c₁ n.u)) n.w (c₁ n.w)) *
            ((T.cornerMat false z * T.cornerMat true y.val) α β *
              (T.cornerMat true w * T.cornerMat false x.val) γ δ)) := by
    intro t t' c₂ e_rx e_ry keep
    have outC : ∀ e ∉ n.colourSums, c₂ e = c e := fun e he => by
      rw [keep e (fun h => he (inJ _ (by simp [h]))) (fun h => he (inJ _ (by simp [h]))),out₁ e he]
    rw [T.chord_old_inner ws word n legsX legsY IO Oold c c₂ ndOld bnd xApart yApart oldAway wh₁ wh₂ z w x.val y.val
      α β γ δ (by rw [keep _ l3 l4]; exact cz) (by rw [keep _ y2 y3]; exact cw) cx cy ca cb cc cd outC]
    have fx : legsX.flatMap c₂ = legsX.flatMap (Function.update c n.rx [t.val]) := List.flatMap_congr fun e he => by
      by_cases h : e = n.rx
      · rw [h,e_rx,Function.update_self]
      · rw [Function.update_of_ne h,outC e (notJ e (xApart e he h))]
    have fy : legsY.flatMap c₂ = legsY.flatMap (Function.update c n.ry [t'.val]) := List.flatMap_congr fun e he => by
      by_cases h : e = n.ry
      · rw [h,e_ry,Function.update_self]
      · rw [Function.update_of_ne h,outC e (notJ e (yApart e he h))]
    have hO : regionValue T.alphabet ws word IO Oold c₂ =
        regionValue T.alphabet ws word IO Oold (Function.update (Function.update c n.u (c₁ n.u)) n.w (c₁ n.w)) := by
      refine regionValue_eq_of_agree T.alphabet ws word Oold IO _ _ fun e notIO inO => ?_
      by_cases hin : e ∈ n.oldInner IO
      · rcases oldAway e inO hin with rfl | rfl | h
        · rw [keep _ u1 u2,Function.update_of_ne (Ne.symm w3),Function.update_self]
        · rw [keep _ w4 w5,Function.update_self]
        · exact absurd h notIO
      · have ej := notJ e hin
        rw [outC e ej,Function.update_of_ne (fun h => ej (inJ _ (by simp [h]))),
          Function.update_of_ne (fun h => ej (inJ _ (by simp [h])))]
    simp only [chordFrame,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [vertexTensor_copyNode T.physical,vertexTensor_copyNode T.physical,fx,fy,hO,
      vertexTensor_strip T ws word c₂ false n.rx n.e₁ n.u n.lx₁ U t.val z (c n.e₁) (c₁ n.u) wrx wlx₁ we₁ wu
        e_rx (by rw [keep _ l3 l4]; exact cz) (outC _ e₁J) (keep _ u1 u2) (valid_length vt) (valid_length vu),
      vertexTensor_strip T ws word c₂ true n.ly₂ n.w n.e₃ n.ry W w t'.val (c₁ n.w) (c n.e₃) wly₂ wry ww we₃
        (by rw [keep _ y2 y3]; exact cw) e_ry (keep _ w4 w5) (outC _ e₃J) (valid_length vw) (valid_length vs)]
    ring
  rw [T.sumCol_strand_cons word false n.rx wrx]
  have s0 : ∀ (f : (ℕ → List ℕ) → K) (c' : ℕ → List ℕ), sumCol T.alphabet.dim word [] f c' = f c' := fun _ _ => rfl
  simp only [T.sumCol_strand_cons word true n.ry wry,s0]
  refine (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ =>
    each t t' (Function.update (Function.update c₁ n.rx [t.val]) n.ry [t'.val])
      (by rw [Function.update_of_ne r1,Function.update_self]) (Function.update_self ..)
      (fun e h1 h2 => by rw [Function.update_of_ne h2,Function.update_of_ne h1])).trans ?_
  simp only [← Finset.sum_mul,← Finset.mul_sum]
  have sx := copy_leg_sum (K := K) legsX ndX n.rx n.lx₂ rxX lxX hneX c x.val x.isLt cx
    (fun k => wordBlock T.q (T.pass false) U z k (c n.e₁) (c₁ n.u))
  have sy := copy_leg_sum (K := K) legsY ndY n.ry n.ly₁ ryY lyY hneY c y.val y.isLt cy
    (fun k => wordBlock T.q (T.pass true) W k w (c₁ n.w) (c n.e₃))
  beta_reduce at sx sy
  rw [sx,sy]

/-- **The old region of the chord** (Theorem 14.10): summed over all its ribbons, the old region is
the COPY nodes without
the roots of the deleted stems, times the left side of (WB) with the interior `O` at the matrix units
`X = E_{βα}`, `Y = E_{δγ}` of the colours of the host ribbons around the bigon. -/
theorem chord_old_value (ws : WordProgram) (word : ℕ → Word) (n : ChordNames) (legsX legsY IO : List ℕ)
    (Oold : List MacroVertex) (U W : Word) (c : ℕ → List ℕ) (ndOld : (n.oldInner IO).Nodup)
    (bnd : ∀ e ∈ [n.e₁,n.e₃,n.lx₂,n.ly₁,n.a,n.b,n.c,n.d], e ∉ n.oldInner IO)
    (ndX : legsX.Nodup) (rxX : n.rx ∈ legsX) (lxX : n.lx₂ ∈ legsX)
    (ndY : legsY.Nodup) (ryY : n.ry ∈ legsY) (lyY : n.ly₁ ∈ legsY)
    (xApart : ∀ e ∈ legsX, e ≠ n.rx → e ∉ n.oldInner IO) (yApart : ∀ e ∈ legsY, e ≠ n.ry → e ∉ n.oldInner IO)
    (oldAway : ∀ e ∈ portList Oold, e ∈ n.oldInner IO → e = n.u ∨ e = n.w ∨ e ∈ IO)
    (wrx : word n.rx = [(T.L.strand false,false)]) (wlx₁ : word n.lx₁ = [(T.L.strand false,false)])
    (wry : word n.ry = [(T.L.strand true,false)]) (wly₂ : word n.ly₂ = [(T.L.strand true,false)])
    (wu : word n.u = U) (we₁ : word n.e₁ = U) (ww : word n.w = W) (we₃ : word n.e₃ = W)
    (wh₁ : word n.h₁ = [(T.L.host,false)]) (wh₂ : word n.h₂ = [(T.L.host,false)])
    (x y α β γ δ : Fin T.q) (cx : c n.lx₂ = [x.val]) (cy : c n.ly₁ = [y.val]) (ca : c n.a = [α.val])
    (cb : c n.b = [β.val]) (cc : c n.c = [γ.val]) (cd : c n.d = [δ.val])
    (vt : Valid T.alphabet.dim U (c n.e₁)) (vs : Valid T.alphabet.dim W (c n.e₃)) :
    regionValue T.alphabet ws word (n.oldInner IO) (T.chordOld legsX legsY Oold n) c =
      (if AllEqual ((legsX.erase n.rx).flatMap c) then 1 else 0) *
        (if AllEqual ((legsY.erase n.ry).flatMap c) then 1 else 0) *
        sumOver T.alphabet.dim W (fun m => ∑ z : Fin T.q, ∑ w : Fin T.q,
          sumOver T.alphabet.dim U (fun n' => wordBlock T.q (T.pass false) U z.val x.val (c n.e₁) n' *
              regionValue T.alphabet ws word IO Oold (Function.update (Function.update c n.u n') n.w m)) *
            wordBlock T.q (T.pass true) W y.val w.val m (c n.e₃) *
            (Matrix.trace (T.Pm z * T.Qm y * Matrix.single β α 1) *
              Matrix.trace (T.Qm w * (T.Pm x * Matrix.single δ γ 1)))) := by
  have ndJ : n.colourSums.Nodup := (List.nodup_append.mp (List.nodup_append.mp ndOld).1).1
  have ndJ' := ndJ
  simp only [ChordNames.colourSums,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,
    List.nodup_nil,and_true] at ndJ'
  obtain ⟨⟨w1,w2,w3,_,_⟩,⟨l1,l2,_,_⟩,⟨y1,_,_⟩,_,_⟩ := ndJ'
  have sub : [n.w,n.lx₁,n.ly₂,n.u].Sublist n.colourSums := List.sublist_append_left [n.w,n.lx₁,n.ly₂,n.u] [n.rx,n.ry]
  have nd4 : [n.w,n.lx₁,n.ly₂,n.u].Nodup := ndJ.sublist sub
  unfold regionValue
  rw [show n.oldInner IO = [n.w,n.lx₁,n.ly₂,n.u] ++ [n.rx,n.ry] ++ IO ++ [n.h₁,n.h₂] from rfl,
    sumCol_append T.alphabet.dim word ([n.w,n.lx₁,n.ly₂,n.u] ++ [n.rx,n.ry] ++ IO) [n.h₁,n.h₂],
    sumCol_append T.alphabet.dim word ([n.w,n.lx₁,n.ly₂,n.u] ++ [n.rx,n.ry]) IO,
    sumCol_append T.alphabet.dim word [n.w,n.lx₁,n.ly₂,n.u] [n.rx,n.ry]]
  rw [sumCol_congr T.alphabet.dim word [n.w,n.lx₁,n.ly₂,n.u] nd4 _ (fun c₁ =>
      ((if AllEqual ((legsX.erase n.rx).flatMap c) then 1 else 0) *
          wordBlock T.q (T.pass false) U ((c₁ n.lx₁).headD 0) x.val (c n.e₁) (c₁ n.u)) *
        ((if AllEqual ((legsY.erase n.ry).flatMap c) then 1 else 0) *
          wordBlock T.q (T.pass true) W y.val ((c₁ n.ly₂).headD 0) (c₁ n.w) (c n.e₃)) *
        (regionValue T.alphabet ws word IO Oold (Function.update (Function.update c n.u (c₁ n.u)) n.w (c₁ n.w)) *
          ((T.cornerMat false ((c₁ n.lx₁).headD 0) * T.cornerMat true y.val) α β *
            (T.cornerMat true ((c₁ n.ly₂).headD 0) * T.cornerMat false x.val) γ δ)))
      c fun c₁ v₁ o₁ => ?_]
  · -- the sums over `w`, the two deleted corner legs and `u`
    have sw : ∀ (es : List ℕ) (f : (ℕ → List ℕ) → K) (c' : ℕ → List ℕ), sumCol T.alphabet.dim word (n.w :: es) f c' =
        sumOver T.alphabet.dim W (fun l => sumCol T.alphabet.dim word es f (Function.update c' n.w l)) :=
      fun es f c' => by simp only [sumCol,ww]
    have su : ∀ (es : List ℕ) (f : (ℕ → List ℕ) → K) (c' : ℕ → List ℕ), sumCol T.alphabet.dim word (n.u :: es) f c' =
        sumOver T.alphabet.dim U (fun l => sumCol T.alphabet.dim word es f (Function.update c' n.u l)) :=
      fun es f c' => by simp only [sumCol,wu]
    have s0 : ∀ (f : (ℕ → List ℕ) → K) (c' : ℕ → List ℕ), sumCol T.alphabet.dim word [] f c' = f c' :=
      fun _ _ => rfl
    simp only [sw,su,s0,T.sumCol_strand_cons word false n.lx₁ wlx₁,T.sumCol_strand_cons word true n.ly₂ wly₂,
      Function.update_self,Function.update_of_ne y1,Function.update_of_ne l1,Function.update_of_ne l2,
      Function.update_of_ne w1,Function.update_of_ne w2,Function.update_of_ne w3,List.headD_cons]
    rw [← sumOver_mul_left]
    refine sumOver_congr _ _ fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [T.cornerMat_false z,T.cornerMat_true y,T.cornerMat_true w,T.cornerMat_false x,trace_mul_single,
      ← Matrix.mul_assoc,trace_mul_single,← sumOver_mul_right',← sumOver_mul_right',← sumOver_mul_left]
    refine sumOver_congr _ _ fun n' _ => ?_
    unfold regionValue
    ring
  · -- the inner sums at fixed colours of `w`, the deleted corner legs and `u`
    have vlx : Valid T.alphabet.dim [(T.L.strand false,false)] (c₁ n.lx₁) := wlx₁ ▸ v₁ n.lx₁ (by simp)
    have vly : Valid T.alphabet.dim [(T.L.strand true,false)] (c₁ n.ly₂) := wly₂ ▸ v₁ n.ly₂ (by simp)
    have vu : Valid T.alphabet.dim U (c₁ n.u) := wu ▸ v₁ n.u (by simp)
    have vw : Valid T.alphabet.dim W (c₁ n.w) := ww ▸ v₁ n.w (by simp)
    obtain ⟨z,cz,_⟩ := valid_single T.alphabet.dim vlx
    obtain ⟨w,cw,_⟩ := valid_single T.alphabet.dim vly
    have out₁ : ∀ e ∉ n.colourSums, c₁ e = c e := fun e he => o₁ e fun h => he (sub.subset h)
    rw [cz,cw]
    simp only [List.headD_cons]
    exact T.chord_old_roots ws word n legsX legsY IO Oold U W c c₁ ndOld bnd ndX rxX lxX ndY ryY lyY xApart yApart
      oldAway wrx wlx₁ wry wly₂ wu we₁ ww we₃ wh₁ wh₂ x y α β γ δ cx cy ca cb cc cd vt vs z w cz cw vu vw out₁

/-- **The new region of the chord** (Theorem 14.10): summed over all its ribbons, the new region is
the COPY nodes without
the roots of the deleted stems, times the interior followed by the merged face with its host passage, cut open at the
host ribbons around the bigon. -/
theorem chord_new_value (ws : WordProgram) (word wordO : ℕ → Word) (n : ChordNames) (legsX legsY IO : List ℕ)
    (Oold Onew : List MacroVertex) (W : Word) (c : ℕ → List ℕ) (ndNew : (n.newInner IO).Nodup) (uw : n.u ≠ n.w)
    (bnd : ∀ e ∈ [n.e₁,n.e₃,n.lx₂,n.ly₁,n.a,n.b,n.c,n.d], e ∉ n.newInner IO)
    (ndX : legsX.Nodup) (ndY : legsY.Nodup)
    (xApart : ∀ e ∈ legsX, e ≠ n.rx → e ∉ n.newInner IO) (yApart : ∀ e ∈ legsY, e ≠ n.ry → e ∉ n.newInner IO)
    (newAway : ∀ e ∈ portList Onew, e ∈ n.newInner IO → e = n.w ∨ e ∈ IO)
    (rename : ∀ c' : ℕ → List ℕ, regionValue T.alphabet ws word IO Onew c' =
      regionValue T.alphabet ws wordO IO Oold (Function.update c' n.u (c' n.e₁)))
    (ww : word n.w = W) (we₃ : word n.e₃ = W)
    (wa' : word n.a' = [(T.L.host,false)]) (wc' : word n.c' = [(T.L.host,false)])
    (wa : word n.a = [(T.L.host,false)]) (wcc : word n.c = [(T.L.host,false)])
    (x y α β γ δ : Fin T.q) (cx : c n.lx₂ = [x.val]) (cy : c n.ly₁ = [y.val]) (ca : c n.a = [α.val])
    (cb : c n.b = [β.val]) (cc : c n.c = [γ.val]) (cd : c n.d = [δ.val]) (vs : Valid T.alphabet.dim W (c n.e₃)) :
    regionValue T.alphabet ws word (n.newInner IO) (T.chordNew legsX legsY Onew n) c =
      (if AllEqual ((legsX.erase n.rx).flatMap c) then 1 else 0) *
        (if AllEqual ((legsY.erase n.ry).flatMap c) then 1 else 0) *
        sumOver T.alphabet.dim W (fun r =>
          regionValue T.alphabet ws wordO IO Oold (Function.update (Function.update c n.u (c n.e₁)) n.w r) *
            Matrix.trace (T.Qm y * Matrix.single β α 1 *
              T.hostBlock W r (c n.e₃) (T.Pm x * Matrix.single δ γ 1))) := by
  set AX : K := if AllEqual ((legsX.erase n.rx).flatMap c) then 1 else 0 with hAX
  set AY : K := if AllEqual ((legsY.erase n.ry).flatMap c) then 1 else 0 with hAY
  have ndWIO : ([n.w] ++ IO).Nodup := (List.nodup_append.mp ndNew).1
  have ndM : [n.a',n.c'].Nodup := (List.nodup_append.mp ndNew).2.1
  have disM : ∀ a ∈ [n.w] ++ IO, ∀ b ∈ [n.a',n.c'], a ≠ b := (List.nodup_append.mp ndNew).2.2
  have ndIO : IO.Nodup := (List.nodup_append.mp ndWIO).2.1
  have wIO : n.w ∉ IO := fun h => (List.nodup_append.mp ndWIO).2.2 n.w (by simp) n.w h rfl
  have memWIO : ∀ e ∈ [n.w] ++ IO, e ∈ n.newInner IO := fun e he => List.mem_append_left _ he
  have memM : ∀ e ∈ [n.a',n.c'], e ∈ n.newInner IO := fun e he => List.mem_append_right _ he
  have bOut : ∀ e ∈ [n.e₁,n.e₃,n.lx₂,n.ly₁,n.a,n.b,n.c,n.d], e ∉ [n.w] ++ IO := fun e he h =>
    bnd e he (memWIO e h)
  have ac : n.a' ≠ n.c' := fun h => (List.nodup_cons.mp ndM).1 (by simp [h])
  have mOut : ∀ e ∈ [n.ly₁,n.lx₂,n.a,n.b,n.c,n.d,n.w,n.e₃], ∀ h ∈ [n.a',n.c'], h ≠ e := by
    intro e he h hh ehe
    subst ehe
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bnd _ (by simp) (memM _ hh)
    · exact bnd _ (by simp) (memM _ hh)
    · exact bnd _ (by simp) (memM _ hh)
    · exact bnd _ (by simp) (memM _ hh)
    · exact bnd _ (by simp) (memM _ hh)
    · exact bnd _ (by simp) (memM _ hh)
    · exact disM _ (by simp) _ hh rfl
    · exact bnd _ (by simp) (memM _ hh)
  -- the COPY nodes read only ribbons outside the region
  have copyPorts : ∀ v ∈ [copyNode T.L (legsX.erase n.rx),copyNode T.L (legsY.erase n.ry)], ∀ p ∈ v.2,
      p.1 ∉ n.newInner IO := by
    intro v hv p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · simp only [copyNode,List.mem_map] at hp
      obtain ⟨l,hl,rfl⟩ := hp
      obtain ⟨hne,hl'⟩ := (ndX.mem_erase_iff).mp hl
      exact xApart l hl' hne
    · simp only [copyNode,List.mem_map] at hp
      obtain ⟨l,hl,rfl⟩ := hp
      obtain ⟨hne,hl'⟩ := (ndY.mem_erase_iff).mp hl
      exact yApart l hl' hne
  have copyAway : ∀ (c' : ℕ → List ℕ) (e : ℕ) (l : List ℕ), e ∈ n.newInner IO →
      ([copyNode T.L (legsX.erase n.rx),copyNode T.L (legsY.erase n.ry)].map
        (vertexTensor T.alphabet ws word (Function.update c' e l))).prod =
      ([copyNode T.L (legsX.erase n.rx),copyNode T.L (legsY.erase n.ry)].map
        (vertexTensor T.alphabet ws word c')).prod := by
    intro c' e l he
    refine prod_update T.alphabet ws word _ c' e l fun v hv hp => ?_
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact copyPorts v hv p hp' he
  have oNoM : ∀ v ∈ Onew, ∀ e ∈ [n.a',n.c'], e ∉ v.2.map Prod.fst := by
    intro v hv e he hp
    rcases newAway e (List.mem_flatMap.mpr ⟨v,hv,hp⟩) (memM e he) with rfl | h
    · exact disM _ (by simp) _ he rfl
    · exact disM _ (List.mem_append_right _ h) _ he rfl
  have copyValue : ∀ c₂ : ℕ → List ℕ, (∀ e ∉ [n.w] ++ IO, c₂ e = c e) →
      ([copyNode T.L (legsX.erase n.rx),copyNode T.L (legsY.erase n.ry)].map
        (vertexTensor T.alphabet ws word c₂)).prod = AX * AY := by
    intro c₂ keep
    have fx : (legsX.erase n.rx).flatMap c₂ = (legsX.erase n.rx).flatMap c := List.flatMap_congr fun e he => by
      obtain ⟨hne,he'⟩ := (ndX.mem_erase_iff).mp he
      exact keep e fun h => xApart e he' hne (memWIO e h)
    have fy : (legsY.erase n.ry).flatMap c₂ = (legsY.erase n.ry).flatMap c := List.flatMap_congr fun e he => by
      obtain ⟨hne,he'⟩ := (ndY.mem_erase_iff).mp he
      exact keep e fun h => yApart e he' hne (memWIO e h)
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [vertexTensor_copyNode T.physical,vertexTensor_copyNode T.physical,fx,fy]
  -- the merged face at an assignment that agrees with `c` outside `w` and the interior
  have face : ∀ c₂ : ℕ → List ℕ, (∀ e ∉ [n.w] ++ IO, c₂ e = c e) → Valid T.alphabet.dim W (c₂ n.w) →
      sumCol T.alphabet.dim word [n.a',n.c']
        (fun c' => ((T.chordJoin n).map (vertexTensor T.alphabet ws word c')).prod) c₂ =
      Matrix.trace (T.Qm y * Matrix.single β α 1 *
        T.hostBlock W (c₂ n.w) (c n.e₃) (T.Pm x * Matrix.single δ γ 1)) := by
    intro c₂ keep vw
    have k₃ : c₂ n.e₃ = c n.e₃ := keep _ (bOut _ (by simp))
    rw [T.chordJoin_value ws word n W c₂ ac (fun h => mOut _ h _ (by simp) rfl) (fun h => mOut _ h _ (by simp) rfl)
      wa' wc' wa wcc ww we₃ (valid_length vw) (by rw [k₃]; exact valid_length vs) y x α β γ δ
      (by rw [keep _ (bOut _ (by simp))]; exact cy) (by rw [keep _ (bOut _ (by simp))]; exact cx)
      (by rw [keep _ (bOut _ (by simp))]; exact ca) (by rw [keep _ (bOut _ (by simp))]; exact cb)
      (by rw [keep _ (bOut _ (by simp))]; exact cc) (by rw [keep _ (bOut _ (by simp))]; exact cd),k₃]
  unfold regionValue
  rw [show n.newInner IO = [n.w] ++ IO ++ [n.a',n.c'] from rfl,
    sumCol_append T.alphabet.dim word ([n.w] ++ IO) [n.a',n.c'],
    sumCol_append T.alphabet.dim word [n.w] IO]
  have s1 : ∀ (f : (ℕ → List ℕ) → K) (c' : ℕ → List ℕ), sumCol T.alphabet.dim word [n.w] f c' =
      sumOver T.alphabet.dim W (fun l => f (Function.update c' n.w l)) := fun f c' => by simp only [sumCol,ww]
  rw [s1,← sumOver_mul_left]
  refine sumOver_congr _ _ fun r vr => ?_
  -- at the colour `r` of `w`
  have inner : ∀ c₂ : ℕ → List ℕ, (∀ e ∉ IO, c₂ e = Function.update c n.w r e) →
      sumCol T.alphabet.dim word [n.a',n.c']
        (fun c' => ((T.chordNew legsX legsY Onew n).map (vertexTensor T.alphabet ws word c')).prod) c₂ =
      (AX * AY * Matrix.trace (T.Qm y * Matrix.single β α 1 * T.hostBlock W r (c n.e₃)
        (T.Pm x * Matrix.single δ γ 1))) * (Onew.map (vertexTensor T.alphabet ws word c₂)).prod := by
    intro c₂ out₂
    have keep : ∀ e ∉ [n.w] ++ IO, c₂ e = c e := fun e he => by
      rw [out₂ e (fun h => he (List.mem_append_right _ h)),
        Function.update_of_ne (fun h => he (by rw [h]; simp))]
    have c₂w : c₂ n.w = r := by rw [out₂ _ wIO,Function.update_self]
    simp only [chordNew,List.map_append,List.prod_append]
    rw [sumCol_mul_left T.alphabet.dim word [n.a',n.c']
      (fun c' => ([copyNode T.L (legsX.erase n.rx),copyNode T.L (legsY.erase n.ry)].map
          (vertexTensor T.alphabet ws word c')).prod * (Onew.map (vertexTensor T.alphabet ws word c')).prod)
      (fun c' => ((T.chordJoin n).map (vertexTensor T.alphabet ws word c')).prod)
      (fun c' e l he => by
        rw [copyAway c' e l (memM e he),prod_update T.alphabet ws word Onew c' e l fun v hv => oNoM v hv e he]) c₂]
    rw [copyValue c₂ keep,face c₂ keep (by rw [c₂w]; exact vr),c₂w]
    ring
  rw [sumCol_congr T.alphabet.dim word IO ndIO _ _ _ fun c₂ _ out₂ => inner c₂ out₂,sumCol_const_mul]
  have rn := rename (Function.update c n.w r)
  have agree : regionValue T.alphabet ws wordO IO Oold
      (Function.update (Function.update c n.w r) n.u (Function.update c n.w r n.e₁)) =
      regionValue T.alphabet ws wordO IO Oold (Function.update (Function.update c n.u (c n.e₁)) n.w r) := by
    refine regionValue_eq_of_agree T.alphabet ws wordO Oold IO _ _ fun e _ _ => ?_
    have e₁w : n.e₁ ≠ n.w := fun h => bOut n.e₁ (by simp) (by rw [h]; simp)
    by_cases hu : e = n.u
    · rw [hu,Function.update_self,Function.update_of_ne e₁w,Function.update_of_ne uw,Function.update_self]
    · by_cases hw' : e = n.w
      · rw [hw',Function.update_of_ne (Ne.symm uw),Function.update_self,Function.update_self]
      · rw [Function.update_of_ne hu,Function.update_of_ne hw',Function.update_of_ne hw',Function.update_of_ne hu]
  unfold regionValue at rn agree
  rw [rn,agree]
  ring

/-- **The white bigon as one chord, on the drawing** (Theorem 14.10, identity (WB)): the old region of the chord,
read with the words `word` of the old drawing, is `q⁻¹` times the new one, read with the words `word'` of the new
drawing, at every colouring of the ribbons outside the two regions. -/
theorem chord_region (ws : WordProgram) (word word' : ℕ → Word) (n : ChordNames) (legsX legsY IO : List ℕ)
    (Oold Onew : List MacroVertex) (U W : Word)
    (ndOld : (n.oldInner IO).Nodup) (ndNew : (n.newInner IO).Nodup)
    (bnd : ∀ e ∈ [n.e₁,n.e₃,n.lx₂,n.ly₁,n.a,n.b,n.c,n.d], e ∉ n.oldInner IO ∧ e ∉ n.newInner IO)
    (ndX : legsX.Nodup) (rxX : n.rx ∈ legsX) (lxX : n.lx₂ ∈ legsX)
    (ndY : legsY.Nodup) (ryY : n.ry ∈ legsY) (lyY : n.ly₁ ∈ legsY)
    (xApart : ∀ e ∈ legsX, e ≠ n.rx → e ∉ n.oldInner IO ∧ e ∉ n.newInner IO)
    (yApart : ∀ e ∈ legsY, e ≠ n.ry → e ∉ n.oldInner IO ∧ e ∉ n.newInner IO)
    (oldAway : ∀ e ∈ portList Oold, e ∈ n.oldInner IO → e = n.u ∨ e = n.w ∨ e ∈ IO)
    (newAway : ∀ e ∈ portList Onew, e ∈ n.newInner IO → e = n.w ∨ e ∈ IO)
    (wrx : word n.rx = [(T.L.strand false,false)]) (wlx₁ : word n.lx₁ = [(T.L.strand false,false)])
    (wry : word n.ry = [(T.L.strand true,false)]) (wly₂ : word n.ly₂ = [(T.L.strand true,false)])
    (wu : word n.u = U) (we₁ : word n.e₁ = U) (ww : word n.w = W) (we₃ : word n.e₃ = W)
    (wh₁ : word n.h₁ = [(T.L.host,false)]) (wh₂ : word n.h₂ = [(T.L.host,false)])
    (ww' : word' n.w = W) (we₃' : word' n.e₃ = W)
    (wa' : word' n.a' = [(T.L.host,false)]) (wc' : word' n.c' = [(T.L.host,false)])
    (wa : word' n.a = [(T.L.host,false)]) (wcc : word' n.c = [(T.L.host,false)])
    (oldU : ∀ a ∈ U, a.1 ∈ T.oldLetters) (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (based : PathChain T.letterPath 1 W) (c : ℕ → List ℕ)
    (natural : IsNaturalMap T.old.dim T.q (T.pass false) W U (fun n' m =>
      regionValue T.alphabet ws word IO Oold (Function.update (Function.update c n.u n') n.w m)))
    (rename : ∀ c' : ℕ → List ℕ, regionValue T.alphabet ws word' IO Onew c' =
      regionValue T.alphabet ws word IO Oold (Function.update c' n.u (c' n.e₁)))
    (x y α β γ δ : Fin T.q) (cx : c n.lx₂ = [x.val]) (cy : c n.ly₁ = [y.val]) (ca : c n.a = [α.val])
    (cb : c n.b = [β.val]) (cc : c n.c = [γ.val]) (cd : c n.d = [δ.val])
    (vt : Valid T.alphabet.dim U (c n.e₁)) (vs : Valid T.alphabet.dim W (c n.e₃)) :
    regionValue T.alphabet ws word (n.oldInner IO) (T.chordOld legsX legsY Oold n) c =
      (T.q : K)⁻¹ * regionValue T.alphabet ws word' (n.newInner IO) (T.chordNew legsX legsY Onew n) c := by
  have uw : n.u ≠ n.w := by
    have ndJ : n.colourSums.Nodup := (List.nodup_append.mp (List.nodup_append.mp ndOld).1).1
    simp only [ChordNames.colourSums,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,
      List.nodup_nil,and_true] at ndJ
    exact Ne.symm ndJ.1.2.2.1
  rw [T.chord_old_value ws word n legsX legsY IO Oold U W c ndOld (fun e he => (bnd e he).1) ndX rxX lxX ndY ryY lyY
      (fun e he h => (xApart e he h).1) (fun e he h => (yApart e he h).1) oldAway wrx wlx₁ wry wly₂ wu we₁ ww we₃
      wh₁ wh₂ x y α β γ δ cx cy ca cb cc cd vt vs,
    T.chord_new_value ws word' word n legsX legsY IO Oold Onew W c ndNew uw (fun e he => (bnd e he).2) ndX ndY
      (fun e he h => (xApart e he h).2) (fun e he h => (yApart e he h).2) newAway rename ww' we₃' wa' wc' wa wcc
      x y α β γ δ cx cy ca cb cc cd vs]
  rw [T.sumOver_old_dim W oldW,T.sumOver_old_dim W oldW]
  simp only [T.sumOver_old_dim U oldU]
  rw [T.chord_widget_map U W oldW based _ natural (c n.e₁) (c n.e₃) (T.valid_old_dim oldU vt)
    (T.valid_old_dim oldW vs) x y (Matrix.single β α 1) (Matrix.single δ γ 1)]
  have pull : ∀ F G : List ℕ → K, sumOver T.old.dim W (fun r => F r * ((T.q : K)⁻¹ * G r)) =
      (T.q : K)⁻¹ * sumOver T.old.dim W (fun r => F r * G r) := fun F G => by
    rw [← sumOver_mul_left]
    exact sumOver_congr _ _ fun r _ => by ring
  rw [pull]
  ring

end ReplayTable

end SymPlGH.Record.Direct
