// Bug 4 of ../README.md. Exits with 17 while other threads make system calls.
package main

import (
	"os"
	"runtime"
	"syscall"
	"time"
)

func main() {
	for i := 0; i < 8; i++ {
		go func() {
			runtime.LockOSThread()
			for {
				syscall.Getpid()
				runtime.Gosched()
			}
		}()
	}
	time.Sleep(5 * time.Millisecond)
	os.Exit(17)
}
