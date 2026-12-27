// gate: parse, gofmt-check and type-check one directory of generated Go.
//
// Used by hive-domain.emit.go before it answers a rendered package: Go text
// that does not parse, is not gofmt-clean or does not type-check (the core
// with its in-package test) is refused, so the emitter never hands out a
// package the Go toolchain would reject. Standard library only; no build,
// no network, no write. Exit 0 and one "OK" line when the package passes,
// exit 1 with one line per problem otherwise, exit 2 on a usage error.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
)

func main() {
	if len(os.Args) != 2 {
		fmt.Println("USAGE gate <dir>")
		os.Exit(2)
	}
	dir := os.Args[1]
	fset := token.NewFileSet()
	paths, err := filepath.Glob(filepath.Join(dir, "*.go"))
	if err != nil || len(paths) == 0 {
		fmt.Println("NO-GO-FILES", dir)
		os.Exit(1)
	}
	var files []*ast.File
	bad := 0
	for _, p := range paths {
		b, err := os.ReadFile(p)
		if err != nil {
			fmt.Println("READ", err)
			bad++
			continue
		}
		f, err := parser.ParseFile(fset, p, b, parser.ParseComments|parser.AllErrors)
		if err != nil {
			fmt.Println("PARSE", err)
			bad++
			continue
		}
		if out, err := format.Source(b); err != nil || !bytes.Equal(out, b) {
			fmt.Println("NOT-GOFMT", filepath.Base(p))
			bad++
		}
		files = append(files, f)
	}
	conf := types.Config{Importer: importer.ForCompiler(fset, "source", nil),
		Error: func(err error) { fmt.Println("TYPE", err); bad++ }}
	// in-package tests type-check together with the package
	pkg, _ := conf.Check("gen", fset, files, nil)
	if bad > 0 || pkg == nil {
		os.Exit(1)
	}
	names := len(pkg.Scope().Names())
	fmt.Printf("OK %s: %d files, %d top-level names\n", pkg.Name(), len(paths), names)
}
