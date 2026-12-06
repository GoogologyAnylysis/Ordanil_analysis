/-
  `veblen.md` 的 Lean 4 形式化。

  约定与说明：

  * 记号中的 `On` 用 Mathlib 的 `Ordinal` 表示。
  * `cof(x)` 在本系统中只取 `1` 或 `ω`，因此用 `Cof` 类型表示。
  * 基本列 `x[n]` 的下标取自然数 `Nat`（表示 `n < ω`）。
  * 文档中的递归（`pred`, `fund`, `gt`, `tri`）不一定是结构递归，
    因此用 `partial def` 实现：可以计算（`#eval`），但不能直接用于证明。
  * `o(x)` 定义为真正的序数，二元版本用 Mathlib 的 `Ordinal.veblen`；
    有限维版本用 Veblen 函数的右嵌套解释（见 `oPhi` / `oChain`）。
  * 文档未明确给出的情形（例如有限维版本中指标全为 0 但参数非 0 的基本列）
    返回 `none`，相关位置有注释说明。
-/
import Mathlib

set_option linter.unusedSimpArgs false

namespace Veblen


/-! ## 1.1 二元 Veblen 函数 -/

namespace Binary

mutual
  /-- 二元 Veblen 记号的项。 -/
  inductive T where
    | zero : T
    | add : PT → T → T
    | phi : T → T → T
  deriving DecidableEq, Repr

  /-- 主项：`0` 与 `φ_a(b)`。 -/
  inductive PT where
    | zero : PT
    | phi : T → T → PT
  deriving DecidableEq, Repr
end

instance : Inhabited T := ⟨.zero⟩
instance : Inhabited PT := ⟨.zero⟩

/-- 把主项看成项。 -/
def PT.toT : PT → T
  | .zero => .zero
  | .phi a b => .phi a b

instance : Coe PT T := ⟨PT.toT⟩

/-- `1 = φ_0(0)`。 -/
def onePT : PT := .phi .zero .zero

/-- `1 = φ_0(0)`。 -/
def one : T := onePT.toT

/-- 在项 `x` 的最右端追加主项 `p`，即计算 `x + p`。 -/
def addPT : T → PT → T
  | .zero, p => p.toT
  | .add a b, p => .add a (addPT b p)
  | .phi a b, p => .add (PT.phi a b) p.toT

/-- 前驱（若存在）。 -/
partial def pred : T → Option T
  | .zero => none
  | .phi a b => if a == .zero && b == .zero then some .zero else none
  | .add a b =>
      if b == .zero then pred a.toT
      else
        match pred b with
        | some b' => if b' == .zero then some a.toT else some (.add a b')
        | none => none

/-- 共尾度。 -/
def cof : T → Ordinal
  | .zero => Ordinal.one
  | .add _ b => cof b
  | .phi a b => if a == .zero && b == .zero then Ordinal.omega else Ordinal.one

/-- 基本列 `x[n]`。对 `n ≥ cof(x)` 采用文档约定 `x[n] = x`。 -/
partial def fund : T → Nat → Option T
  | .zero, n => if n = 0 then none else some .zero
  | .add a b, n => (fund b n).map fun bn => .add a bn
  | .phi a b, n =>
      if a == .zero && b == .zero then
        -- x = 1
        if n = 0 then some .zero else some (.phi a b)
      else if a == .zero then
        -- x = φ_0(b)，b ≠ 0
        if cof b == .one then
          -- b = b' + 1
          match pred b with
          | some b' =>
              let p : PT := PT.phi a b'
              if n = 0 then some p.toT
              else (fund (.phi a b) (n - 1)).map fun xn => addPT xn p
          | none => none
        else
          -- b 为极限
          (fund b n).map fun bn => .phi a bn
      else
        match pred a with
        | some a' =>
            if b == .zero then
              -- a = a' + 1, b = 0
              if n = 0 then some (.phi a' .zero)
              else (fund (.phi a b) (n - 1)).map fun xn => .phi a' xn
            else if cof b == .one then
              -- a = a' + 1, b = b' + 1
              match pred b with
              | some b' =>
                  if n = 0 then some (addPT (PT.phi a b').toT onePT)
                  else (fund (.phi a b) (n - 1)).map fun xn => .phi a' xn
              | none => none
            else
              -- a = a' + 1, b 为极限
              (fund b n).map fun bn => .phi a bn
        | none =>
            -- a 为极限
            if cof b == .omega then
              (fund b n).map fun bn => .phi a bn
            else
              (fund a n).map fun an => .phi an b

/- 项的序数解释。 -/
mutual
  noncomputable def o : T → Ordinal
    | .zero => 0
    | .add a b => oPT a + o b
    | .phi a b => Ordinal.veblen (o a) (o b)
end

/-- 项的（语法）序关系 `x > y`。 -/
partial def gt : T → T → Bool
  | .zero, _ => false
  | .add a b, .add c d =>
      if gt a.toT c.toT then true
      else if a.toT == c.toT then gt b d
      else false
  | .add a b, .phi c d => gt (.add a b) (.add (PT.phi c d) .zero)
  | .add _ _, .zero => true
  | .phi _ _, .zero => true
  | .phi a b, .add c d => gt (.add (PT.phi a b) .zero) (.add c d)
  | .phi a b, .phi c d =>
      if a == c then gt b d
      else if gt a c then gt (.phi a b) d
      else gt b (.phi c d)

/-- `x ≥ y`。 -/
def ge (x y : T) : Bool := !gt y x

/-- `x < y`。 -/
def lt (x y : T) : Bool := gt y x

/-- `x ≤ y`。 -/
def le (x y : T) : Bool := !gt x y

/-- `gt` 的命题形式。 -/
def Gt (x y : T) : Prop := gt x y = true

/-- `ge` 的命题形式。 -/
def Ge (x y : T) : Prop := ge x y = true

/- 良构项集合 `OT`。 -/
mutual
  def OT : T → Prop
    | .zero => True
    | .add a b => OTPT a ∧ OT b ∧ a ≠ .zero ∧ b ≠ .zero ∧ Ge a.toT b
    | .phi a b => OT a ∧ OT b ∧ (b = .zero ∨ Gt (.phi a b) b)

  def OTPT : PT → Prop
    | .zero => True
    | .phi a b => OT a ∧ OT b ∧ (b = .zero ∨ Gt (.phi a b) b)
end

end Binary

/-! ## 1.2 有限维 Veblen 函数 -/

namespace FinDim

mutual
  /-- 有限维 Veblen 记号的项。
      `φ(a_L, …, a_0)` 用列表 `[a_L, …, a_0]` 表示（表头是 a_L，表尾是 a_0）。 -/
  inductive T where
    | zero : T
    | add : PT → T → T
    | phi : List T → T

  /-- 主项。 -/
  inductive PT where
    | zero : PT
    | phi : List T → PT
end

instance : Inhabited T := ⟨.zero⟩
instance : Inhabited PT := ⟨.zero⟩

/-- 把主项看成项。 -/
def PT.toFT : PT → T
  | .zero => .zero
  | .phi xs => .phi xs

instance : Coe PT T := ⟨PT.toFT⟩

/- 项的规模，用于良基递归。 -/
mutual
  def sizeT : T → Nat
    | .zero => 0
    | .add a b => sizePT a + sizeT b + 1
    | .phi args => sizeArgs args + 1

  def sizePT : PT → Nat
    | .zero => 0
    | .phi args => sizeArgs args + 1

  def sizeArgs : List T → Nat
    | [] => 0
    | a :: rest => sizeT a + sizeArgs rest + 1
end

/- 语法相等（由于 `φ` 的参数是 `List T`，Lean 不能自动派生 `DecidableEq`）。 -/
mutual
  def beqT : T → T → Bool
    | .zero, .zero => true
    | .add a b, .add c d => beqPT a c && beqT b d
    | .phi xs, .phi ys => beqArgs xs ys
    | _, _ => false
  termination_by x y => sizeT x + sizeT y
  decreasing_by
    all_goals simp only [sizeT, sizePT, sizeArgs]
    all_goals omega

  def beqPT : PT → PT → Bool
    | .zero, .zero => true
    | .phi xs, .phi ys => beqArgs xs ys
    | _, _ => false
  termination_by x y => sizePT x + sizePT y
  decreasing_by
    all_goals simp only [sizeT, sizePT, sizeArgs]
    all_goals omega

  def beqArgs : List T → List T → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqT x y && beqArgs xs ys
    | _, _ => false
  termination_by xs ys => sizeArgs xs + sizeArgs ys
  decreasing_by
    all_goals simp only [sizeT, sizePT, sizeArgs]
    all_goals omega
end

/-- 是否为 0。 -/
def isZero (x : T) : Bool := beqT x .zero

/-- 所有参数都为 0。 -/
def allZero (args : List T) : Bool := args.all isZero

/-- `φ(0)` 与 `φ(0,0)` 都表示 `1`。 -/
def isOneArgs (args : List T) : Bool :=
  allZero args && (args.length == 1 || args.length == 2)

/-- 在项 `x` 的最右端追加主项 `p`。 -/
def addPT : T → PT → T
  | .zero, p => p.toFT
  | .add a b, p => .add a (addPT b p)
  | .phi xs, p => .add (PT.phi xs) p.toFT

/-- 前驱（若存在）。 -/
partial def pred : T → Option T
  | .zero => none
  | .phi args => if isOneArgs args then some .zero else none
  | .add a b =>
      if isZero b then pred a.toFT
      else
        match pred b with
        | some b' => if isZero b' then some a.toFT else some (.add a b')
        | none => none

/-- 共尾度。有限维情形下除 `1` 以外都是极限。 -/
def cof : T → Cof
  | .zero => .one
  | .add _ b => cof b
  | .phi args => if isOneArgs args then .one else .omega

/-- 辅助函数：在反转后的指标表中寻找最靠右的非零项。
    `k` 是已经越过的零的个数。 -/
def activeIndexAux : List T → Nat → Option (List T × T × Nat)
  | [], _ => none
  | x :: xs, k =>
      if isZero x then activeIndexAux xs (k + 1)
      else some (xs.reverse, x, k + 1)

/-- 对指标表 `[a_L, …, a_1]`，找出最靠右（指标最小）的非零项 `a_i`。
    返回 `(pfx, a_i, i)`，其中 `pfx = [a_L, …, a_{i+1}]`，
    且 `a_{i-1}, …, a_1` 全为 0。 -/
def activeIndex (indices : List T) : Option (List T × T × Nat) :=
  activeIndexAux indices.reverse 0

/-- 基本列。文档未覆盖的情形（全零指标且参数非 0）返回 `none`。 -/
partial def fund : T → Nat → Option T
  | .zero, n => if n = 0 then none else some .zero
  | .add a b, n => (fund b n).map fun bn => .add a bn
  | .phi args, n =>
      match args with
      | [] => none
      | [a] =>
          -- φ(a) = φ_a(0)
          if isZero a then
            if n = 0 then some .zero else some (.phi [a])
          else if cof a == .one then
            match pred a with
            | some a' =>
                let p : PT := .phi [a']
                if n = 0 then some p.toFT
                else (fund (.phi [a]) (n - 1)).map fun xn => addPT xn p
            | none => none
          else
            (fund a n).map fun an => .phi [an]
      | _ =>
          let indices := args.dropLast
          let a0 := (args.getLast?).getD .zero
          match activeIndex indices with
          | none =>
              -- 指标全为 0
              if isZero a0 then
                if n = 0 then some .zero else some (.phi args)
              else
                none
          | some (pfx, ai, i) =>
              let zeros : List T := List.replicate (i - 1) .zero
              if cof ai == .one then
                match pred ai with
                | some ai' =>
                    if isZero a0 then
                      -- a_i = a_i' + 1, a_0 = 0
                      if n = 0 then some .zero
                      else
                        (fund (.phi args) (n - 1)).map fun xn =>
                          .phi (pfx ++ [ai'] ++ [xn] ++ zeros)
                    else if cof a0 == .one then
                      -- a_i = a_i' + 1, a_0 = a_0' + 1
                      match pred a0 with
                      | some a0' =>
                          if n = 0 then
                            some (.phi (pfx ++ [ai] ++ zeros ++ [a0']))
                          else
                            (fund (.phi args) (n - 1)).map fun xn =>
                              .phi (pfx ++ [ai'] ++ [xn] ++ zeros)
                      | none => none
                    else
                      -- a_i = a_i' + 1, a_0 为极限
                      (fund a0 n).map fun a0n =>
                        .phi (pfx ++ [ai] ++ zeros ++ [a0n])
                | none => none
              else
                -- a_i 为极限
                (fund ai n).map fun ain =>
                  .phi (pfx ++ [ain] ++ zeros ++ [a0])

/-- 比较指标表：先比长度，再从高位（表头）逐项比较。 -/
def compareIdx (cmp : T → T → Bool) (xs ys : List T) : Ordering :=
  if xs.length > ys.length then .gt
  else if xs.length < ys.length then .lt
  else
    let rec go : List T → List T → Ordering
      | [], [] => .eq
      | x :: xs, y :: ys =>
          if cmp x y then .gt
          else if cmp y x then .lt
          else go xs ys
      | _, _ => .eq
    go xs ys

/-- 把单参数 `φ(a)` 看作 `φ(a, 0)`。 -/
def normArgs (args : List T) : List T :=
  if args.length == 1 then args ++ [.zero] else args

/-- 项的序关系 `x > y`（文档第 6 条）。
    指标表按“长度优先、再从高位逐项”比较；
    这一实现等价于文档给出的 `▷` / `f` 递归。 -/
partial def gt : T → T → Bool
  | .zero, _ => false
  | .add a b, .add c d =>
      if gt a.toFT c.toFT then true
      else if beqT a.toFT c.toFT then gt b d
      else false
  | .add a b, .phi ys => gt (.add a b) (.add (PT.phi ys) .zero)
  | .add _ _, .zero => true
  | .phi _, .zero => true
  | .phi xs, .add c d => gt (.add (PT.phi xs) .zero) (.add c d)
  | .phi xs, .phi ys =>
      let nx := normArgs xs
      let ny := normArgs ys
      let ix := nx.dropLast
      let iy := ny.dropLast
      let agx := (nx.getLast?).getD .zero
      let agy := (ny.getLast?).getD .zero
      match compareIdx gt ix iy with
      | .gt => gt (.phi xs) agy
      | .lt => gt agx (.phi ys)
      | .eq => gt agx agy

/-- 主项的左序 `x ▷ y`（文档第 5 条）。 -/
partial def tri : T → T → Bool
  | .zero, _ => false
  | _, .zero => true
  | .add _ _, _ => false
  | .phi _, .add _ _ => false
  | .phi xs, .phi ys =>
      if xs.length > ys.length then true
      else if xs.length < ys.length then false
      else
        match xs, ys with
        | [], [] => false
        | x :: xs, y :: ys =>
            if gt x y then true
            else if beqT x y then tri (.phi xs) (.phi ys)
            else false
        | _, _ => false

/-- `x ≥ y`。 -/
def ge (x y : T) : Bool := !gt y x

/-- `x < y`。 -/
def lt (x y : T) : Bool := gt y x

/-- `x ≤ y`。 -/
def le (x y : T) : Bool := !gt x y

/-- `gt` 的命题形式。 -/
def Gt (x y : T) : Prop := gt x y = true

/-- `ge` 的命题形式。 -/
def Ge (x y : T) : Prop := ge x y = true

/-! ### 序数解释 `o` -/

/- 序数解释；用规模作为良基递归的度量。 -/
mutual
  noncomputable def o : T → Ordinal
    | .zero => 0
    | .add a b => oPT a + o b
    | .phi args => oPhi args
  termination_by x => sizeT x
  decreasing_by
    all_goals simp only [sizeT]
    all_goals omega

  noncomputable def oPT : PT → Ordinal
    | .zero => 0
    | .phi args => oPhi args
  termination_by x => sizePT x
  decreasing_by
    all_goals simp only [sizePT]
    all_goals omega

  /-- `φ(a_L, …, a_0)` 的序数解释。 -/
  noncomputable def oPhi : List T → Ordinal
    | [] => 0
    | [a] => Ordinal.veblen (o a) 0
    | a :: b :: rest => Ordinal.veblen (o a) (oChain (b :: rest))
  termination_by xs => sizeArgs xs
  decreasing_by
    all_goals simp only [sizeArgs]
    all_goals omega

  /-- “参数链”的解释：`[a]` 解释为 `o a`，`[a, b, …]` 解释为右嵌套的 Veblen 函数。 -/
  noncomputable def oChain : List T → Ordinal
    | [] => 0
    | [a] => o a
    | a :: b :: rest => Ordinal.veblen (o a) (oChain (b :: rest))
  termination_by xs => sizeArgs xs
  decreasing_by
    all_goals simp only [sizeArgs]
    all_goals omega
end

/- 良构项集合 `OT`（文档第 7 条）。 -/
mutual
  def OT : T → Prop
    | .zero => True
    | .add a b => OTPT a ∧ OT b ∧ a ≠ .zero ∧ b ≠ .zero ∧ Ge a.toFT b
    | .phi args =>
        args ≠ [] ∧
        (∀ t ∈ args, OT t) ∧
        (isOneArgs args = true ∨
          (∃ t ∈ args, t ≠ .zero) ∧ (∀ t ∈ args, Gt (.phi args) t))

  def OTPT : PT → Prop
    | .zero => True
    | .phi args =>
        args ≠ [] ∧
        (∀ t ∈ args, OT t) ∧
        (isOneArgs args = true ∨
          (∃ t ∈ args, t ≠ .zero) ∧ (∀ t ∈ args, Gt (.phi args) t))
end

end FinDim

end Veblen
